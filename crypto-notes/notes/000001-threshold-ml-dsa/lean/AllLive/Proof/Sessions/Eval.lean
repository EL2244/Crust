import AllLive.Proof.Sessions.Via
/-! # The parts of a step at fixed oracles, in the games that read pads by digests -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (cells)
variable {G : Setting} {Z α β : Type} {V : Z → Type}

abbrev Tbl (G : Setting) := (z : Low G) → z.Ans
abbrev LK (G : Setting) := KS G (Low.Ans (G := G))
abbrev Masking (G : Setting) := Fixed G → G.Party → Dig → Dig → Fin G.r.K → Vec 5 Fq → Kept G → L G (Vec 5 Fq × Kept G)
/-- The games with exact draws differ in the masking alone. -/
def masked (μ : Masking G) : Sim G (Low.Ans (G := G)) := { redrawn true true with mask := μ }
theorem masked_inner : masked (G := G) (inner false) = redrawn true true := rfl
theorem masked_summed : masked (G := G) summed = flat := rfl
/-- The masking changes the record of responses alone. -/
def Masking.Keeps (μ : Masking G) : Prop := ∀ b i s lb k v K, Leaves (fun r => r.2 = { K with sent := r.2.sent }) (μ b i s lb k v K)
theorem inner_keeps : Masking.Keeps (G := G) (inner false) := fun _ _ _ _ _ _ _ => leaves_map _ fun _ => rfl
theorem summed_keeps : Masking.Keeps (G := G) summed := fun _ _ _ _ _ _ _ => leaves_map _ fun _ => rfl
theorem leaves_fixed {t : (z : Z) → V z} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed t p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)

/-! ## Code on the hash of FIPS 204 -/
def steerAt (r : Row) (f : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (w : Vec 6 Fq) : Option Pick :=
  let X := cells A r.hid w; let ct (j : Fin 8) := take 48 (f (mu ++ w1Encode (X.w1 j)))
  (r.choose t X fun j => sampleInBall (f (ct j))).map fun j => ⟨ct j, sampleInBall (f (ct j))⟩
/-- The input whose answer gives `μ`. -/
def muIn (f : Bytes → Out) (k : PK) (msg : Bytes) : Bytes := take 64 (f k.encode) ++ msg
section
variable (t : (z : Z) → V z) {hash : Bytes → Prog Z V Out}
theorem noDraw_digest (h : ∀ y, NoDraw (hash y)) (k : PK) (msg : Bytes) : NoDraw (digest hash k msg) :=
  noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem eval_digest (k : PK) (msg : Bytes) :
    eval t (digest hash k msg) = take 64 (eval t (hash (muIn (fun y => eval t (hash y)) k msg))) := by
  simp [digest, muIn]
theorem noDraw_steer (h : ∀ y, NoDraw (hash y)) (r : Row) (A T mu w) : NoDraw (r.steer hash A T mu w) :=
  noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => trivial
theorem eval_steer (r : Row) (A T mu w) : eval t (r.steer hash A T mu w) = steerAt r (fun y => eval t (hash y)) A T mu w := by
  simp only [Row.steer, steerAt, eval_bind, eval_each, eval_map, eval_pure]
theorem noDraw_accepts (h : ∀ y, NoDraw (hash y)) (ω k msg s) : NoDraw (accepts hash ω k msg s) :=
  noDraw_bind (noDraw_bind (noDraw_bind (noDraw_digest h ..) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ =>
    noDraw_bind (h _) fun _ => trivial) fun _ => trivial
end
theorem asked_accepts (f : Bytes → Out) (ω k msg s) : muIn f k msg ∈ asked f (accepts call ω k msg s) := by
  simp [accepts, verify, recompute, digest, muIn]
theorem ofFn_head (o : Out) : List.ofFn (head o) = take 64 o := by
  refine List.ext_getElem (by simp only [take, List.length_take, List.length_ofFn]; rfl) fun i _ _ => ?_
  simp only [take, head, List.getElem_take, List.getElem_ofFn]; rfl
theorem getD_take (o : Out) : (fun p : Fin 64 => (take 64 o).getD p 0) = head o := by
  funext p; rw [← ofFn_head, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact p.2), List.getElem_ofFn]

/-! ## Values at a table -/
variable (g : Tbl G)
def Tbl.f : Bytes → Out := fun y => g (.f y)
def Tbl.value : Low G → Dig
  | .s (.commit a j sd) => g (.s (.commit a j sd)) | .s (.session a mu cms sum) => g (.s (.session a mu cms sum))
  | .s (.label a cts) => g (.s (.label a cts)) | .f y => head (g (.f y)) | .tok n => g (.tok n) | _ => 0
def cmAt (w : Outer.Written G) (gid : Dig) (j : G.Party) (sd : Seed) : Dig := (w (gid, j, sd)).elim (g (.s (.commit gid j sd))) (·.1)
def padAt (w : Outer.Written G) (gid : Dig) (j : G.Party) (sd : Seed) : G.r.Wraps :=
  (w (gid, j, sd)).elim (g (.pads gid j (g (.s (.commit gid j sd))))) (·.2)
def muAt (b : Fixed G) (msg : Bytes) : Bytes := take 64 (g.f (muIn g.f b.k.pk msg))
def picksAt (b : Fixed G) (e : Session G.r) (pads : G.Party → G.r.Wraps) (k : Fin G.r.K) : Option Pick :=
  steerAt G.r g.f b.k.a.2 b.k.t e.mu (G.r.opened (e.sum k - ∑ j, pads j k))
def labelOf (e : Session G.r) (picks : Fin G.r.K → Option Pick) : Point G.r G.κ := .label e.ssid fun k => (picks k).map (·.ctilde)
def knownAt (b : Fixed G) (i : G.Party) (lb : Dig) (k : Fin G.r.K) : Vec 5 Fq :=
  ∑ j, let x := if j ∈ G.C then maskOf (g (.s (.mask (b.key i j) lb k))) else 0; if i < j then x else -x

/-! ## The log -/
/-- `K'` is `K` with more true entries in the log. -/
def Grown (K K' : Kept G) : Prop := ∃ l, K' = { K with log := l ++ K.log } ∧ ∀ e ∈ l, e.2 = g.value e.1
theorem Grown.refl (K : Kept G) : Grown g K K := ⟨[], rfl, by simp⟩
variable {g}
theorem Grown.trans {K K' K'' : Kept G} (h : Grown g K K') (h' : Grown g K' K'') : Grown g K K'' := by
  obtain ⟨l, rfl, t⟩ := h; obtain ⟨l', rfl, t'⟩ := h'
  exact ⟨l' ++ l, by simp, fun e he => (List.mem_append.1 he).elim (t' e) (t e)⟩
theorem Grown.mem {K K' : Kept G} (h : Grown g K K') {e} (he : e ∈ K.log) : e ∈ K'.log := by
  obtain ⟨l, rfl, -⟩ := h; exact List.mem_append_right _ he
theorem Grown.fields {K K' : Kept G} (h : Grown g K K') :
    K'.written = K.written ∧ K'.sent = K.sent ∧ K'.opened = K.opened ∧ K'.tested = K.tested := by
  obtain ⟨l, rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
theorem Grown.true {K K' : Kept G} (h : Grown g K K') : ∀ e ∈ K'.log, e ∈ K.log ∨ e.2 = g.value e.1 := by
  obtain ⟨l, rfl, t⟩ := h; exact fun e he => (List.mem_append.1 he).symm.imp_right (t e)
theorem Grown.note (K : Kept G) (z : Low G) : Grown g K (K.note z (g.value z)) := ⟨[(z, g.value z)], rfl, by simp⟩
theorem Kept.Apart.of_sub {K K' : Kept G} (a : K'.Apart) (h : ∀ e ∈ K.log, e ∈ K'.log) : K.Apart :=
  fun x hx y hy => a x (h x hx) y (h y hy)
variable (g)
/-- `K` after the calls of `p`. -/
def heard (p : P α) (K : Kept G) : Kept G := { K with log := (asked g.f p).map (fun y => (.f y, head (g.f y))) ++ K.log }
theorem grown_heard (p : P α) (K : Kept G) : Grown g K (heard g p K) :=
  ⟨_, rfl, fun e he => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 he; rfl⟩
theorem mem_heard {p : P α} {y} (h : y ∈ asked g.f p) (K : Kept G) : (Low.f y, head (g.f y)) ∈ (heard g p K).log :=
  List.mem_append_left _ (List.mem_map_of_mem h)
variable (μ : Masking G) (b : Fixed G)
theorem fixed_then (p : LK G α) (f : α → LK G β) (K : Kept G) :
    fixed g ((p >>= f) K) = (fixed g (p K)).bind fun y => fixed g (f y.1 y.2) := fixed_bind g (p K) _
theorem fixed_onF {p : P α} (h : NoDraw p) (K : Kept G) : fixed g (onF (masked μ) p K) = .pure (eval g.f p, heard g p K) := by
  induction p generalizing K with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask y k ih =>
    refine (ih (g.f y) (h _) (K.note (.f y) (head (g.f y)))).trans ?_
    simp [heard, asked, Kept.note]
theorem fixed_digest (msg : Bytes) (K : Kept G) : fixed g (onF (masked μ) (digest call b.k.pk msg) K) =
    .pure (muAt g b msg, heard g (digest call b.k.pk msg) K) := by
  rw [fixed_onF g μ (p := digest call b.k.pk msg) (noDraw_digest noDraw_call _ _), eval_digest]; rfl
theorem fixed_commit (w gid j sd) : fixed g ((masked μ).h b w (.commit gid j sd)) = .pure (cmAt g w gid j sd) := by
  show fixed g (Option.elim _ _ _) = _
  unfold cmAt; cases w (gid, j, sd) <;> rfl
theorem fixed_pad (w gid j sd k) : fixed g ((masked μ).h b w (.commitPad gid j sd k)) = .pure (padAt g w gid j sd k) := by
  show fixed g (Option.elim _ _ _) = _
  unfold padAt; cases w (gid, j, sd) <;> rfl
/-- Parts with sure values that keep the records. -/
theorem fixed_each {n : ℕ} {f : Fin n → LK G α} {v : Fin n → α} {K : Kept G} (h : ∀ j, fixed g (f j K) = .pure (v j, K)) :
    fixed g ((each n f : LK G _) K) = .pure (v, K) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, K)) (funext fun j => j.elim0)
  | succ n ih =>
    rw [each, fixed_then, h 0, PMF.pure_bind, fixed_then, ih fun j => h j.succ, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, K)) (Fin.cons_self_tail v)
theorem fixed_pads (gid) (sds : G.Party → Seed) (K : Kept G) : fixed g ((each G.r.N fun j => each G.r.K fun k =>
    ask (masked μ) b (.commitPad gid j (sds j) k) : LK G _) K) = .pure (fun j => padAt g K.written gid j (sds j), K) :=
  fixed_each g fun j => fixed_each g fun k => by rw [ask, fixed_map, fixed_pad, PMF.pure_map]
theorem fixed_picks (e : Session G.r) (pads : G.Party → G.r.Wraps) (K : Kept G) : fixed g ((each G.r.K fun k =>
    up (G.r.steer (masked μ).f b.k.a.2 b.k.t e.mu (G.r.opened (e.sum k - ∑ j, pads j k))) : LK G _) K) =
    .pure (picksAt g b e pads, K) :=
  fixed_each g fun k => by
    rw [up, fixed_map, fixed_eval g (p := G.r.steer (masked μ).f _ _ _ _) (noDraw_steer (fun _ => noDraw_call _) _ _ _ _ _),
      eval_steer, PMF.pure_map]; rfl
theorem fixed_known (i lb k) (K : Kept G) : fixed g (known (masked μ) b i lb k K) = .pure (knownAt g b i lb k, K) := by
  rw [known, fixed_then, fixed_each g (v := fun j => if j ∈ G.C then maskOf (g (.s (.mask (b.key i j) lb k))) else 0) fun j => by
    split_ifs <;> rfl, PMF.pure_bind]; rfl
theorem fixed_opens {n : ℕ} (gid) (e : Fin n → G.Party) (sd : Fin n → Seed) (K : Kept G) : ∃ K', Grown g K K' ∧
    (∀ j, K.written (gid, e j, sd j) = none → (Low.s (.commit gid (e j) (sd j)), g (.s (.commit gid (e j) (sd j)))) ∈ K'.log) ∧
    fixed g ((each n fun j => opens (masked μ) b gid (e j) (sd j) : LK G _) K) =
      .pure (fun j => cmAt g K.written gid (e j) (sd j), K') := by
  induction n generalizing K with
  | zero => exact ⟨K, .refl g K, fun j => j.elim0, congrArg (fun v => PMF.pure (v, K)) (funext fun j => j.elim0)⟩
  | succ n ih =>
    let K₁ := if (K.written (gid, e 0, sd 0)).isSome then K else K.note (.s (.commit gid (e 0) (sd 0))) (cmAt g K.written gid (e 0) (sd 0))
    have g₁ : Grown g K K₁ := by
      simp only [K₁, cmAt]; cases K.written (gid, e 0, sd 0)
      exacts [.note K _, .refl g K]
    obtain ⟨K', g', m', e'⟩ := ih (fun j => e j.succ) (fun j => sd j.succ) K₁
    refine ⟨K', g₁.trans g', fun j hc => ?_, ?_⟩
    · cases j using Fin.cases with
      | zero => exact g'.mem (by simp [K₁, cmAt, hc, Kept.note])
      | succ j => exact m' j (by rw [g₁.fields.1]; exact hc)
    · rw [each, fixed_then, opens, fixed_map, fixed_commit, PMF.pure_map, PMF.pure_bind, fixed_then]
      erw [e']
      rw [PMF.pure_bind, g₁.fields.1]
      exact congrArg (fun v => PMF.pure (v, K')) (funext fun j => by cases j using Fin.cases <;> rfl)
end AllLive.Proof
