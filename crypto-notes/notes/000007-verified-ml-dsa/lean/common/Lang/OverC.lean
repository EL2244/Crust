import Lang.Over
/-! Under Keccak, the added questions change nothing in the run of the tree of C. -/
namespace MlDsa.Lang.C
variable {α β γ : Type} {h g : Head} {top : Bool} {ix sc sc' : List Nat} {ρ : Places} {t m : St}

/-- The run does not fault. -/
def Calm (y : Comp β) : Prop := ∃ b, .fault ∉ b ∧ .fault ∉ (y.run.run b).2
theorem Calm.right {z : Comp γ} {Q : γ → Prop} {k : γ → Comp β} (q : Quiet z Q) (c : Calm (z >>= k)) : ∃ a, Q a ∧ Calm (k a) := by
  obtain ⟨b, h1, h2⟩ := c
  obtain ⟨a, u, k1, k2, k4⟩ := quiet_step q h1 h2
  exact ⟨a, k1, u, k2, k4 ▸ h2⟩
theorem Calm.first {y : Comp γ} {k : γ → Comp β} (a : App y) (a' : ∀ c, App (k c)) (c : Calm (y >>= k)) : .fault ∉ (y.run.run []).2 := by
  obtain ⟨b, -, h2⟩ := c
  obtain ⟨e, w⟩ := bind_more (y := y) a' b
  rw [w, a.run] at h2
  exact fun z => h2 (List.mem_append_left _ (List.mem_append_right _ z))
theorem Calm.next {y : Comp γ} {k : γ → Comp β} {v : γ} (a : App y) (n : .fault ∉ (y.run.run []).2) (r : (y.run.run []).1 = some v)
    (c : Calm (y >>= k)) : Calm (k v) := by
  obtain ⟨b, h1, h2⟩ := c
  rw [comp_bind, a.run, r] at h2
  exact ⟨_, fun z => (List.mem_append.1 z).elim h1 n, h2⟩
theorem Calm.of {y : Comp β} (n : .fault ∉ (y.run.run []).2) : Calm y := ⟨[], nofun, n⟩
theorem yields_quiet {x y : Comp α} {v : α} (r : relLeak.opt.R x y) (e : y = pure v) : Yields x (· = v) := fun tr a u k => by
  have := congrArg Prod.fst (r tr)
  rw [e] at this
  exact Option.some.inj ((congrArg Prod.fst k).symm.trans this.symm)
theorem then_eq {x x' : Comp α} {k k' : α → Comp β} {P : α → Prop} (e : x = x') (y : Yields x' P) (z : ∀ a, P a → k a = k' a) : x >>= k = x' >>= k' :=
  e ▸ y.congr z

/-- The callee g at its start. -/
def Start (g h : Head) (s : St) : Prop := h = g ∧ ∃ vs as, s = g.frame vs as ∧ vs.length = g.nargs ∧ as.length = g.params.length
theorem write_self {u : St} {r : Region} (k : r.off + r.len ≤ (u.arr r.a).size) : u.write r (u.read r) = u := by
  refine st_ext rfl (Array.size_modify ..) fun a => ?_
  rw [St.write, arr_change]
  split
  · next e =>
    rw [← e.1]
    refine vec_ext size_splice fun i _ => ?_
    rw [rd_splice, St.read, size_slice k]
    split
    · rw [rd_slice_lt (by omega)]; congr 1; omega
    · rfl
  · rfl
/-- After the code of a hash function, the question to Keccak writes what is there. -/
theorem idle {d : Dom} {k : Nat} {n u : St} (hc : (hasher d k).body.wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m)
    (s : Start (hasher d k).head h (ρ.view m)) (r : ((sem keccakOracle (hasher d k).body ρ m).run.run []).1 = some n) (q : Pre h ix sc' ρ u n) :
    (OptionT.lift (xof (askO keccakOracle) d ((List.range k).flatMap fun j => (u.read (ρ.at j)).toList) (ρ.at k).len) >>= fun y =>
      pure (u.write (ρ.at k) y.toArray) : Comp St) = pure u := by
  obtain ⟨-, vs, as, e, h1, h2⟩ := s
  obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero h1
  obtain ⟨bs, y, rfl⟩ : ∃ bs y, as = bs ++ [y] := (List.eq_nil_or_concat as).elim (fun z => by simp [z, hasher] at h2) fun ⟨a, b, z⟩ => ⟨a, b, by simp [z]⟩
  obtain rfl : k = bs.length := by simpa [hasher] using h2.symm
  have ey : (ρ.view m).arr bs.length = y := by rw [e]; simp [Head.frame, St.arr]
  obtain ⟨w, h3, h4, -, h5⟩ := hasher_den (O := keccakOracle) d bs y (ey ▸ p.ty.len _) []
  have tw := (Stmt.twin (O := keccakOracle) _ hc p.ap []).2
  have f := congrArg Prod.fst (den_eq_full keccakOracle (hasher d bs.length).body (ρ.view m) [])
  rw [show noLeak [] = [] from rfl, e, h3, ← e] at f
  unfold sem at r; unfold full at f
  rw [r, ← f] at tw
  obtain ⟨rfl, kept⟩ := tw
  have ln : (ρ.at bs.length).len = y.size := by rw [← p.ap.size, ey]
  simp only [input, view_arr, ← q.eq.read] at h4 h5
  funext tr
  show (fun x : Bytes × Events => (some (u.write _ x.1.toArray), x.2)) ((xof (askO keccakOracle) d _ _).run tr) = (some u, tr)
  rw [xof_askO, h4, ln]
  dsimp only
  rw [← h5, write_self (by rw [q.eq.arr]; exact q.ap.inb _)]

/-- The trees of c and c' run alike under Keccak. -/
def Equal (P : Head → St → Prop) (c c' : Stmt) : Prop :=
  ∀ {h : Head} {top : Bool} {ix sc sc' : List Nat} {ρ : Places} {t m : St}, c'.wf h top ix sc = .ok sc' → Pre h ix sc ρ t m → P h (ρ.view m) →
    Calm (sem keccakOracle c' ρ m) → run keccakOracle h sc c top ρ t = run keccakOracle h sc c' top ρ t
theorem post {c : Stmt} (hc : c.wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m) (n : .fault ∉ ((sem keccakOracle c ρ m).run.run []).2) :
    Yields (run keccakOracle h sc c top ρ t) fun u => ∃ k, Pre h ix sc' ρ u k ∧ Keep ix m k ∧ ((sem keccakOracle c ρ m).run.run []).1 = some k :=
  fun a u _ e => by
    have r := run_result hc p n a
    rw [e] at r
    revert r
    rcases ((sem keccakOracle c ρ m).run.run []).1 with _ | k
    · exact False.elim
    · exact fun r => ⟨k, r.1, r.2, rfl⟩
theorem yields_open {s : St} {e : E} {v : Int} (k : e.eval s = some v) : Yields (e.open keepAll s) (· = v) :=
  (Yields.any _).bind fun _ _ => by rw [defined_eq k]; exact .pure rfl
theorem yields_store {s : St} {e : E} {T : Ty} {x : Nat} {o} {v : Int} (k : stored s T x o e = some v) : Yields (store keepAll s T x o e) (· = v) :=
  (Yields.any _).bind fun _ _ => by rw [defined_eq k]; exact .pure rfl

theorem shape (c : Stmt) : ∀ h sc, (toS h sc c.link).2 = (toS h sc c.over).2 ∧ (toS h sc c.link).1.leave = (toS h sc c.over).1.leave := by
  induction c with
  | seq a b iha ihb => intro h sc; exact ⟨by simp only [Stmt.link, Stmt.over, toS, (iha h sc).1, (ihb h _).1], by
      funext s; simp only [Stmt.link, Stmt.over, toS, S.leave, (iha h sc).1, (iha h sc).2, (ihb h _).2]⟩
  | call g b res x =>
    intro h sc
    cases x with
    | none => exact ⟨rfl, rfl⟩
    | some x => simp only [Stmt.link, Stmt.over, toS]; split <;> exact ⟨trivial, rfl⟩
  | _ => exact fun _ _ => ⟨rfl, rfl⟩

theorem rounds_equal {c c' : Stmt} {i : Nat} (ih : Equal (fun _ _ => True) c c') (lv : (toS h (i :: sc) c).1.leave = (toS h (i :: sc) c').1.leave)
    {u : Nat} {n : String} {hi : E} (hc : c'.wf h top (i :: ix) (i :: sc) = .ok sc')
    (h1 : i < h.vars.length) (h2 : i ∉ sc) (h3 : (h.var i).w = .u64) (hu : u < 2 ^ 64)
    (hhi : ∀ t m, Pre h ix sc ρ t m → ∃ ty, U (ρ.view t) hi ty u) :
    ∀ (r k : Nat) (t m : St), r = u - k → k < 2 ^ 64 → Pre h ix sc ρ t m → t.var i = k →
      Calm (loop (fun k s => sem keccakOracle c' ρ (s.set i k)) r k m) →
      rounds keepAll i (fun s => (E.bin .lt (.var n .u64 i) hi).open keepAll (ρ.view s))
          (fun s => do pure ((toS h (i :: sc) c).1.leave (← run keccakOracle h (i :: sc) c top ρ s))) k t =
        rounds keepAll i (fun s => (E.bin .lt (.var n .u64 i) hi).open keepAll (ρ.view s))
          (fun s => do pure ((toS h (i :: sc) c').1.leave (← run keccakOracle h (i :: sc) c' top ρ s))) k t := by
  have test : ∀ {k t m}, k < 2 ^ 64 → Pre h ix sc ρ t m → t.var i = k →
      Yields ((E.bin .lt (.var n .u64 i) hi).open keepAll (ρ.view t)) (· = bit (k < u)) := fun {k t m} hk p hv => by
    obtain ⟨_, a⟩ := hhi t m p
    exact yields_open ((U.var (s := ρ.view t) (n := n) (t := .u64) (by decide) hv hk).cmp a (.inl ⟨rfl, .rfl⟩)).ev
  have app : ∀ r k s, App (loop (fun k s => sem keccakOracle c' ρ (s.set i k)) r k s) := relAppend.loop fun _ _ => App.hexec _ _ _
  rw [lv]
  intro r
  induction r with
  | zero =>
    intro k t m e hk p hv _
    rw [rounds]; conv => rhs; rw [rounds]
    exact (test hk p hv).congr fun _ a => by rw [a, bit_neg (by omega), if_pos (by decide), if_pos (by decide)]
  | succ r ihr =>
    intro k t m e hk p hv G
    rw [rounds]; conv => rhs; rw [rounds]
    refine (test hk p hv).congr fun _ a => ?_
    rw [a, bit_pos (by omega), if_neg (by decide), if_neg (by decide)]
    simp only [bind_assoc, pure_bind]
    have en : InScope (i :: sc) t (m.set i k) := ⟨p.eq.arrs, p.eq.nv.trans size_wr.symm, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [var_set (p.nv ▸ h1), hv]
      · exact (p.eq.var y hy).trans (rd_wr_ne (a := m.vars) (i := i) (j := y) fun e => h2 (e ▸ hy)).symm⟩
    have p' := p.set (h3 ▸ hk) en
    have nf := G.first (App.hexec _ _ _) (app r _)
    refine then_eq (ih hc p' trivial (.of nf)) (post hc p' nf) fun v ⟨n', a, b, ran⟩ => ?_
    have q := leave_scope c' (sc := i :: sc) (h := h) (a.eq.mono (wf_grows c' hc)) fun _ => id
    have vi : ((toS h (i :: sc) c').1.leave v).var i = k := (q.var i List.mem_cons_self).trans ((b.2 i List.mem_cons_self).trans (var_set (p.nv ▸ h1)))
    rw [if_pos ⟨vi, by omega⟩, if_pos ⟨vi, by omega⟩]
    exact ihr (k + 1) _ n' (by omega) (by omega) ⟨a.ap, a.ty, junk_scope (q.mono fun _ => List.mem_cons_of_mem _) h2, a.nv, p.sub⟩
      (var_set (q.nv ▸ a.nv ▸ h1)) (G.next (App.hexec _ _ _) nf ran)

theorem call_equal {b b' : Stmt} (ih : Equal (Start g) b b') {res : Expr} {args : List Expr} {arrs : List Slice} {x : Option Nat}
    (hc : (Stmt.call g b' res x args arrs).wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m) (G : Calm (sem keccakOracle (.call g b' res x args arrs) ρ m))
    (dst : Option Obj) (hd : InScope sc (dst.elim t (·.enter t)) m) :
    let c := fun b => S.call (sig g b) (toS g (List.range g.nargs) b).1 (result g res) dst
      ((args.zip g.vars).map fun (e, v) => into h v.w e) ((arrs.zip g.params).map fun (y, p) => arg h y p)
    (c b).exec (askO keccakOracle) keepAll top ρ t = (c b').exec (askO keccakOracle) keepAll top ρ t := by
  have hc' := hc
  simp only [Stmt.wf, bind_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq] at hc'
  obtain ⟨hg, sg, h1, h2, h3, h4, h5, h6⟩ := hc'
  have h5 := forIn_ok (P := fun z : Slice × Arr => z.1.wf h sc z.2.w z.2.out = .ok ()) (fun z r e => by
    simp only [bind_ok, pure_ok, need_ok, exists_unit] at e; exact ⟨e.2.2.symm, e.1⟩) h5
  replace p : Pre h ix sc ρ _ m := ⟨p.ap, p.ty, hd, p.nv, p.sub⟩
  simp only [S.exec]
  simp only [sem, hexec] at G
  generalize dst.elim t (·.enter t) = t at p
  obtain ⟨vs, e1, G⟩ := G.right (Quiet.mapM (Quiet.value _) args)
  obtain ⟨rs, e2, G⟩ := G.right (Quiet.mapM (Quiet.region _) arrs)
  obtain ⟨_, hf, G⟩ := G.right (Quiet.check _)
  obtain ⟨a1, a2, a3, a4⟩ := enter hc p e1 e2 hf
  have fit := hf
  simp only [Head.fits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at fit
  refine (Yields.any _).congr fun _ _ => ?_
  simp only [sig] at a1 ⊢
  rw [defined_eq a1, pure_bind, pure_bind]
  refine (yields_quiet (relLeak.opt.mapM (rel_place relLeak relLeak_emit ρ t) _)
    ((congrArg (List.mapM · _) place_quiet).trans (mapM_pure (spans_ok p g.params e2 h3.2 h5 fit.2)))).congr fun _ e => ?_
  subst e
  refine (Yields.any _).congr fun _ _ => ?_
  rw [p.eq.arrs]
  have app : ∀ u (z : Nat → St), App (value keepAll u res >>= fun v => (pure (z v) : Comp St)) := fun u z =>
    relAppend.opt.bind (relAppend.value relAppend_all _ _) fun _ => relAppend.opt.pure _
  exact congrArg (· >>= _) (ih h1 a3 ⟨rfl, vs, _, a4, fit.1.1, by simpa using fit.1.2⟩ (.of (G.first (App.hexec _ _ _) fun _ => app _ _)))

theorem hash_equal (d : Dom) (k : Nat) : Equal (Start (hasher d k).head) (hasher d k).body (.seq (hasher d k).body (question d k)) := by
  intro h top ix sc sc' ρ t m hc p s G
  obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
  have nf := G.first (App.hexec _ _ _) fun _ => App.hexec _ _ _
  generalize e : (hasher d k).body = B at h1 nf
  simp only [run, toS, S.exec, toS_scope B h1]
  subst e
  refine (bind_pure _).symm.trans ((post h1 p nf).congr fun u ⟨n, q, _, r⟩ => ?_)
  simp only [question, Stmt.wf, bind_ok, pure_ok, exists_unit] at h2
  have a : ∀ j, At (ρ.view n) (Lang.whole j) ⟨j, 0, (ρ.at j).len⟩ := fun j => ⟨rfl, rfl, congrArg some (q.ap.size j), by rw [q.ap.size]; exact Nat.le_of_eq (Nat.zero_add _)⟩
  simp only [question, toS, S.exec]
  rw [asked q (each_map a _) (forM_ok h2.2.1), answered q (a k) h2.1, pure_bind, pure_bind, List.map_map, List.flatMap_map]
  exact (idle h1 p s r q).symm

theorem equal (c : Stmt) : Equal (fun _ _ => True) c.link c.over := by
  induction c with
  | seq a b iha ihb =>
    intro _ _ _ _ _ _ _ _ hc p _ G
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    have nf := G.first (App.hexec _ _ _) fun _ => App.hexec _ _ _
    simp only [run, Stmt.link, Stmt.over, toS, S.exec, (shape a _ _).1, toS_scope _ h1]
    exact then_eq (iha h1 p trivial (.of nf)) (post h1 p nf) fun _ ⟨_, q, _, r⟩ => ihb h2 q trivial (G.next (App.hexec _ _ _) nf r)
  | ite c a b iha ihb =>
    intro h _ _ sc _ ρ t m hc p _ G
    simp only [Stmt.over, Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, _, h2, _, h3, rfl⟩ := hc
    obtain ⟨v, hv, G⟩ := G.right (Quiet.shown _ c)
    refine (yields_open (toC_at p.ty (view_scope p.eq) h1 hv).u.ev).congr fun _ q => ?_
    subst q
    by_cases z : v = 0
    · rw [if_pos z] at G
      rw [if_pos (by omega), if_pos (by omega), (shape b _ _).2]
      exact congrArg (· >>= _) (ihb h3 p trivial G)
    · rw [if_neg z] at G
      rw [if_neg (by omega), if_neg (by omega), (shape a _ _).2]
      exact congrArg (· >>= _) (iha h2 p trivial G)
  | «for» i lo hi b ih =>
    intro h _ ix sc _ ρ t m hc p _ G
    simp only [Stmt.over, Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨h1, h2, h3, _, h4, rfl⟩ := hc
    have ni : i ∉ sc := by simpa using h3.1.2
    obtain ⟨x, hl, G⟩ := G.right (Quiet.shown _ lo)
    obtain ⟨u, hu, G⟩ := G.right (Quiet.shown _ hi)
    have sw : ∀ v, Pre h ix sc ρ (t.set i v) m := fun v => ⟨p.ap, p.ty, junk_scope p.eq ni, p.nv, p.sub⟩
    have r1 := (toC_at (pub := true) p.ty (view_scope (sw junk).eq) h1 hl).mono (to64 _)
    have r2 := (toC_at (pub := true) p.ty (view_scope (sw x).eq) h2 hu).mono (to64 _)
    have go := fun {hi' : E} k => rounds_equal (n := name (h.var i).name) (hi := hi') ih (shape b _ _).2 h4 h3.1.1 ni h3.2 r2.lt k _ x _ m rfl
      r1.lt (sw x) (var_set (p.eq.nv ▸ p.nv ▸ h3.1.1)) G
    simp only [run, Stmt.link, Stmt.over, toS, S.exec]
    refine (yields_store r1.stored).congr fun _ q => ?_
    subst q
    cases e : fixed hi
    · simp only [e, Bool.false_eq_true, if_false, Option.isSome_some, if_true, Int.toNat_natCast, bind_assoc]
      refine (yields_store r2.stored).congr fun _ q => ?_
      subst q
      simp only [pure_bind]
      exact go fun _ _ _ => ⟨_, (U.lit r2.lt).keep (u := .u64) (by decide) r2.lt⟩
    · simp only [e, if_true, Option.isSome_none, Bool.false_eq_true, if_false, Int.toNat_natCast, pure_bind]
      refine go fun t' m' q => ⟨_, (toC_at q.ty (view_scope q.eq) h2 ?_).u⟩
      cases hi <;> first | exact hu | cases e | skip
      rw [← hu]; simp only [Expr.eval, p.ap.size, q.ap.size]
  | call g b res x args arrs ih =>
    intro h _ _ sc _ ρ t m hc p _ G
    have k := call_equal (fun a b _ c => ih a b trivial c) hc p G
    cases x with
    | none => exact k none p.eq
    | some x =>
      simp only [run, Stmt.link, Stmt.over, toS]
      split
      · exact congrArg (· >>= _) (k none p.eq)
      · exact k _ (enter_scope p.eq (fun _ => id) x)
  | xof d y ys =>
    intro h _ _ sc _ ρ t m hc p _ G
    have k := @hash_equal d ys.length
    simp only [Stmt.link, Stmt.over] at hc G ⊢
    generalize (hasher d ys.length).body = b at hc G k
    exact call_equal k hc p G none p.eq
  | _ => exact fun _ _ _ _ => rfl

/-- **Under Keccak the two trees have the same events**, what they show included. -/
theorem timed_over {es : List Proc} (hP : (Program.check es).isOk = true) {p : Proc} (hp : p.over ∈ es) {ins : List Bytes}
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : .fault ∉ trace keccakOracle p.over ins) :
    timed keccakOracle p.link ins = timed keccakOracle p.over ins := by
  cases hf : p.over.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits _ _ ins hf] at hn; exact absurd List.mem_cons_self hn
  obtain ⟨-, -, -, sc, hc⟩ := entry_ok hP _ hp
  obtain ⟨a1, -, a3⟩ := entry_start hP hp keccakOracle hi hf
  exact congrArg (fun x : Comp St => (x.run.run []).2) (equal p.body hc a1 trivial (.of (a3 ▸ hn)))

end MlDsa.Lang.C
