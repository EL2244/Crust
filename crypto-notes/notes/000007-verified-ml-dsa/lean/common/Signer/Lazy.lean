import Signer.LazyDef
import Prob.ReadsFacts
import Target.UsesLeaky
import OnProgram.Refine
/-! The reductions with tables drawn in full have the meaning of those that draw entries as they read them. -/
namespace MlDsa.Signer.Lazy
open Skel Skel.Q Skel.Dist Classical Spec Reads
open Problems (Y Env Key Rho Mat Sb Sol bytesOf rhoBytes tOf unifT keyLaw matLaw xaLaw upd)
open Modular (Fq)
open Cover (Rets)
variable {X : Type} (K : Kind X) (M : Mat) (k : Key) (e : Point → Cell)

/-- The tables of the eager reduction. -/
def envOf : Env := Env.plant ⟨fun ρ => (e (.inl ρ)).1, fun c => (e (.inr c)).2.2⟩ k.ρ M
def padOf : Orc.Pad := fun ρ => (e (.inl ρ)).2.1
theorem xa_env (x : Cell) : (env M k x).xa k.ρ = M := if_pos rfl
theorem xa_envOf : (envOf M k e).xa k.ρ = M := if_pos rfl
theorem chal_eq (y : Y) : (env M k (e (named (bytesOf y)))).chal y = (envOf M k e).chal y := by
  unfold Env.chal Env.sib
  refine congrArg (fun s : Stream => Sig.sampleInBall (fun t => ((bytesOf s).getD (t / 8) 0).testBit (t % 8)) ((bytesOf s).drop 8)) ?_
  refine congrArg (fun c => (e (.inr c)).2.2) (funext fun i => ?_)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt]
theorem cut_eq (y : Y) (i : Nat) (h : i < 64) : Fin.ofNat 256 ((bytesOf y).getD i 0) = y ⟨i, h⟩ := by
  simp [bytesOf, List.getD_eq_getElem?_getD, h]
theorem full_eq (y : Y) : full (env M k (e (named (bytesOf y)))) y = full (envOf M k e) y := by
  unfold full
  have : named (bytesOf y) = .inr fun i => y ⟨i.val, by omega⟩ := congrArg Sum.inr (funext fun i => cut_eq y i (by omega))
  rw [this]; rfl
theorem pass_eq (v : View) : passOf (env M k (e (named (bytesOf v.y)))) k v = passOf (envOf M k e) k v := by
  unfold passOf
  rw [chal_eq, full_eq, xa_env, xa_envOf]
theorem fix_pass1 (v : View) : fix e (pass M k v) = .ret (v, passOf (envOf M k e) k v) := by
  rw [← pass_eq]; rfl
theorem known_eq (p : XQ) : Orc.known (env M k (e (point p))) (fun _ => (e (point p)).2.1) p = Orc.known (envOf M k e) (padOf e) p := by
  obtain ⟨d, x, i⟩ := p
  cases d <;> rfl
theorem fix_mapM (l : List View) : fix e (l.mapM (pass M k)) = .ret (l.map fun v => (v, passOf (envOf M k e) k v)) := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [Orc.mapM_cons', fix_bind, fix_pass1]; simp only [Prog.bind, fix_map, ih]; rfl
theorem fix_upTo {Q A α β : Type} (stops : β → Bool) (f : Rd Q A β) (g : Prog Q A α) (h : α → β) (z : fix e f = g.map h) (n κ : Nat) :
    fix e (upTo stops (fun _ => f) n κ) = (upTo (fun a => stops (h a)) (fun _ => g) n κ).map (·.map h) := by
  induction n generalizing κ with
  | zero => rfl
  | succ n ih =>
    simp only [upTo, fix_bind, z, Orc.map_bind', Orc.bind_map']
    refine congrArg _ (funext fun a => ?_)
    split
    · rfl
    · rw [fix_map, ih, Orc.map_map', Orc.map_map']; rfl
theorem fix_loop (o : Option (List View)) (μ : Bytes) :
    fix e (o.elim (upTo (·.2.stops) (fun _ => (up (askR { μ })).bind (pass M k)) 1024 0) (·.mapM (pass M k))) =
      (o.elim (upTo (fun v => (passOf (envOf M k e) k v).stops) (fun _ => askR { μ }) 1024 0) .ret).map
        (·.map fun v => (v, passOf (envOf M k e) k v)) := by
  cases o with
  | some l => exact fix_mapM M k e l
  | none => exact fix_upTo e _ _ _ _ (by rw [fix_bind, fix_up]; simp only [fix_pass1]; rfl) _ _
theorem fix_xof (w : Top) (p : XQ) : fix e (wrap K M k w (.xof p)) =
    ((Orc.known (envOf M k e) (padOf e) p).elim (askH p) .ret).map fun y => (.y y, w) := by
  simp only [wrap, fix_bind, fix_up]
  split
  · rw [← known_eq]; rfl
  · next h =>
    rw [Quant.Up.held_eq (envOf M k e) (padOf e)] at h
    rw [Option.not_isSome_iff_eq_none.1 h]; rfl
theorem fix_sign (w : Top) (g quick ext msg rnd) : fix e (wrap K M k w (.sign g quick ext msg rnd)) = match g, w.tr with
    | 0, some tr =>
      if Refused ext msg.nat then .ret (.seen [.reply [] []], w) else
      (if ext then .ret msg.nat else (askH (hpt (bytesOf tr ++ msg.nat))).map bytesOf).bind fun μ =>
      ((w.memo.lookup (rnd, μ)).elim (upTo (fun v => (passOf (envOf M k e) k v).stops) (fun _ => askR { μ }) 1024 0) .ret).map fun l =>
        (.seen ((K.tell k quick (l.map fun v => (v, passOf (envOf M k e) k v))).map outside), { w with memo := ((rnd, μ), l) :: w.memo })
    | _, _ => .ret (.seen [], w) := by
  obtain ⟨made, tr, memo⟩ := w
  cases g <;> cases tr <;> try rfl
  simp only [wrap]
  split
  · rfl
  · simp only [fix_bind, fix_up, fix_map, fix_loop, Orc.map_map', List.map_map]
    simp only [show ((·.1) ∘ fun v => (v, passOf (envOf M k e) k v)) = id from rfl, List.map_id]
theorem fix_machine {ι : Type} (code) (tr : ι → Processor.Trs Entry) (w : Top) (c : Cmd) :
    fix e (wrap (machine code tr) M k w c) = Signer.wrap (envOf M k e) (padOf e) k w c := by
  cases c with
  | xof p => exact fix_xof ..
  | make => exact fix_up ..
  | sign g quick ext msg rnd => rw [fix_sign]; simp only [Signer.wrap, machine, List.map_map]; rfl
  | again | expose => exact fix_fail e
theorem fix_leaky (w : Top) (c : Cmd) : fix e (wrap leaky M k w c) = Leaky.wrap (envOf M k e) (padOf e) k w c := by
  cases c with
  | xof p => exact fix_xof ..
  | make => exact fix_up ..
  | sign g quick ext msg rnd => rw [fix_sign]; simp only [Leaky.wrap, leaky, List.map_map]; rfl
  | again | expose => exact fix_fail e
theorem fix_serve {α : Type} (T : Rd Low LowAns α) (l : Book) :
    fix e (T.via (serve M k) l) = (fix e T).via (simStep M (envOf M k e).chal k.t) l := by
  refine fix_pass e (fun l q => ?_) (fun _ _ => rfl) T l
  cases q with
  | inl p => simp only [serve, simStep, fix_up, Orc.map_map']
  | inr r =>
    simp only [serve, simStep, fix, Prog.map, Prog.bind]
    exact congrArg _ (funext fun y => by rw [← Use.simView_eq M k.t r (chal_eq M k e y)]; rfl)
noncomputable def claimed (r : Forgery × Top) : Rd Low LowAns Sol :=
  (read (named (Sig.Encode.sigC r.1.2.2.nat))).bind fun x => up (claim (env M k x) k r)
theorem fix_claimed (r) : fix e (claimed M k r) = claim (envOf M k e) k r := by
  have s : (env M k (e (named (Sig.Encode.sigC r.1.2.2.nat)))).sib (Sig.Encode.sigC r.1.2.2.nat) =
    (envOf M k e).sib (Sig.Encode.sigC r.1.2.2.nat) := rfl
  rw [claimed, fix_bind, fix_read, Prog.bind, fix_up]
  unfold claim Problems.sigW1 Problems.solOf
  rw [s, xa_env, xa_envOf]
theorem fix_free (r) : fix e (free M k r) = Signer.free (envOf M k e) M k.t r := by
  unfold free Signer.free
  split
  · rfl
  · rw [fix_bind, fix_up]
    exact congrArg _ (funext fun y => by rw [← chal_eq]; rfl)
theorem fix_gap (r) : fix e (gap M k r) = .ret (Signer.gap (envOf M k e) M k.t r) := by
  unfold gap Signer.gap
  split
  · next z h => rw [fix_map, fix_read, h]; dsimp only; rw [← chal_eq]; rfl
  · next h => rw [h]; rfl

variable (A : Prog (Cmd × X) Ans Forgery) (g : Nat)
/-- The adversary against the specification for one key. -/
noncomputable def down : Adv := ((K.front g).run A).map fun r => (if r.1.1 = g then 0 else 1, r.1.2)
theorem simulate_eq : simulate K M k A g = (((down K A g).via (wrap K M k) {}).bind (claimed M k)).via (serve M k) [] := by
  unfold simulate wrapper down
  rw [run_over, run_over]
  simp only [Wrapper.run, via_map', via_bind', Orc.map_bind']
  erw [Orc.map_bind', via_map', Orc.map_bind']
  exact congrArg _ (funext fun a => by rw [claimed, via_bind'])
theorem down_machine {ι : Type} (code) (tr : ι → Processor.Trs Entry) (A g) :
    down (machine code tr) A g = one (fun e => Processor.opened (code e)) (Processor.through (toMachine tr) () A) g := by
  unfold down one Processor.through machine
  dsimp only
  rw [run_over, run_over]
  simp only [Wrapper.run, via_map', Orc.map_map']
  erw [Orc.map_map', via_map', Orc.map_map']
  rfl
theorem down_leaky (A g) : down leaky A g = Leaky.one (A.mapQ (·.1)) g := by
  unfold down Leaky.one
  have : ∀ (T : Prog (Cmd × Unit) Ans Forgery) w, (T.mapQ (·.1)).via (Leaky.absorb g) w = T.via (fun w c => Leaky.absorb g w c.1) w :=
    fun T => by induction T with
      | ret a => exact fun _ => rfl
      | ask q k ih => intro w; simp only [Prog.mapQ, Prog.via, ih]
      | coin d k ih => intro w; simp only [Prog.mapQ, Prog.via, ih]
  rw [this]
  rfl

/-! ### The law of the tables -/
def cells (xa : Rho → Mat) (pad : Orc.Pad) (sb : Sb) : Point → Cell
  | .inl ρ => (xa ρ, pad ρ, fun _ => 0)
  | .inr c => (fun _ _ => 0, [], sb c)
noncomputable def tables (d : Skel.Dist Sb) : Skel.Dist (Point → Cell) := d.bind fun sb => xaLaw.bind fun xa => Orc.padLaw.map (cells xa · sb)
theorem xa_mass : xaLaw.mass = 1 := prodF_mass _ (fun _ => Problems.PK.mass_matLaw) _
theorem tables_mass {d : Skel.Dist Sb} (h : d.mass = 1) : (tables d).mass = 1 := by
  have a := xa_mass
  have b := Orc.padLaw_mass
  unfold mass at *
  simp only [tables, E_bind, E_map, a, b, h]
theorem tables_again {d : Skel.Dist Sb} {sb : Name → Skel.Dist Stream} (h : ∀ c G, d.E G = (sb c).E fun s => d.E fun f => G (setAt f c s)) (j G) :
    (tables d).E G = (law sb j).E fun x => (tables d).E fun e => G (setAt e j x) := by
  cases j with
  | inl ρ =>
    have z : ∀ xa pad f A s, setAt (cells xa pad f) (.inl ρ) (A, s, fun _ => 0) = cells (setAt xa ρ A) (setAt pad ρ s) f :=
      fun xa pad f A s => funext fun j => by cases j <;> simp only [setAt, cells, Sum.inl.injEq, reduceCtorEq, if_false]; split <;> rfl
    have p : ∀ G : Orc.Pad → Rat, Orc.padLaw.E G = strings.E fun s => Orc.padLaw.E fun pad => G (setAt pad ρ s) :=
      prodF_resample _ (Orc.iid_mass (Orc.octets_mass _) _) _ FinSum.nodup_univ (FinSum.mem_univ ρ)
    simp only [tables, law, E_bind, E_map, z]
    rw [E_congr d fun f => Problems.PK.plant ρ _, E_comm d]
    refine E_congr _ fun A => ?_
    rw [E_comm strings]
    refine E_congr _ fun f => ?_
    rw [E_comm strings]
    exact E_congr _ fun xa => p _
  | inr c =>
    have z : ∀ xa pad f s, setAt (cells xa pad f) (.inr c) (fun _ _ => 0, [], s) = cells xa pad (setAt f c s) :=
      fun xa pad f s => funext fun j => by cases j <;> simp only [setAt, cells, Sum.inr.injEq, reduceCtorEq, if_false]; split <;> rfl
    simp only [tables, law, E_bind, E_map, z]
    exact h c _
theorem unif_again (c : Name) (G : Sb → Rat) : (unifT Sb).E G = (unifT Stream).E fun s => (unifT Sb).E fun f => G (setAt f c s) := by
  simp only [Orc.unifT_fun (ι := Name) (α := Stream) (fun _ => 0)]
  exact prodF_resample _ Problems.PF.unifT_mass _ FinSum.nodup_univ (FinSum.mem_univ c) G
theorem pure_again (sb : Sb) (c : Name) (G : Sb → Rat) :
    (Dist.pure sb).E G = (Dist.pure (sb c)).E fun s => (Dist.pure sb).E fun f => G (setAt f c s) := by
  simp only [E_pure]
  exact congrArg G (funext fun j => by unfold setAt; split <;> simp [*])
/-- setUp and then F, or ρ and then entries as they are read. -/
theorem start_eq {α : Type} {d : Skel.Dist Sb} {sb : Name → Skel.Dist Stream} (hm : d.mass = 1)
    (h : ∀ c G, d.E G = (sb c).E fun s => d.E fun f => G (setAt f c s)) (t) (F : Env × Orc.Pad × Rho → Orc α) (T : Key → Rd XQ Y α)
    (z : ∀ ρ e, fix e (T ⟨ρ, t⟩) = F (envOf M ⟨ρ, t⟩ e, padOf e, ρ)) : (Prog.coin (setUp d M) F).Alike (start sb t T) := fun _ st s G => by
  simp only [start, Prog.run, E_bind]
  rw [E_congr _ fun ρ => drawn_eq (tables_mass hm) (tables_again h) (T ⟨ρ, t⟩) _ st s G]
  simp only [setUp, tables, Prog.run, E_bind, E_map, z]
  rw [E_comm (unifT Rho)]
  refine E_congr _ fun f => ?_
  rw [E_comm (unifT Rho)]
  rfl

/-! ### Reads -/
/-- An attempt reads one entry. -/
def upper : Low ⊕ Point → Nat | .inl q => q.isReq | .inr _ => 1
theorem serve_budget (l : Book) (q) : (serve M k l q).Budget isRead (upper q) := by
  rcases q with (p | r) | j
  · exact up_free _ fun _ => rfl
  · exact fun y _ => (read_budget _ (Nat.le_refl 1)).bind (m := 0) fun _ _ _ => trivial
  · exact Orc.budget_map (read_budget _ (Nat.le_refl 1)) _
theorem pass_budget (v) : (pass M k v).Budget upper 1 := Orc.budget_map (read_budget _ (Nat.le_refl 1)) _
theorem mapM_len {Q A α β : Type} (f : α → Prog Q A β) (l : List α) : Rets (fun r => r.length = l.length) (l.mapM f) := by
  induction l with
  | nil => exact rfl
  | cons a l ih => rw [Orc.mapM_cons']; exact Cover.rets_bind _ fun _ => ih.map fun r hr => by simp [hr]
variable (hK : ∀ k w, (K.make k w).Budget Low.isReq 0 ∧ (Use.Ok w → Rets (fun r => Use.Ok r.2) (K.make k w)))
include hK
theorem wrap_budget (w : Top) (c : Cmd) (h : Use.Ok w) : (wrap K M k w c).Budget upper (Use.cost c) := by
  have ask : ∀ p, (askH p).Budget Low.isReq 0 := fun p => Hop.Hard.askH_budget p (Nat.le_refl 0)
  cases c with
  | xof p =>
    refine Prog.Budget.bind (n := 1) (m := 0) ?_ fun o => up_budget (fun _ => Nat.le_refl _) (Orc.budget_map ?_ _)
    · split
      · exact Orc.budget_map (read_budget _ (Nat.le_refl 1)) _
      · trivial
    · cases o <;> first | exact ask p | trivial
  | make => exact up_budget (fun _ => Nat.le_refl _) (hK k w).1
  | sign g quick ext msg rnd =>
    simp only [wrap]
    split
    · split
      · trivial
      · refine Prog.Budget.bind (n := 0) (m := 4096) (up_budget (c' := Low.isReq) (fun _ => Nat.le_refl _) ?_) fun μ => Orc.budget_map ?_ _
        · split
          · trivial
          · exact Orc.budget_map (ask _) _
        · cases z : w.memo.lookup (rnd, μ) with
          | none =>
            exact (Hop.Hard.upTo_budget (m := 1 + 1) (fun _ => (up_budget (c' := Low.isReq) (fun _ => Nat.le_refl _)
              (Hop.Hard.askR_budget _ (Nat.le_refl 1))).bind (pass_budget M k)) 1024 0).mono (by decide)
          | some l => have := h.look _ l z; exact (Orc.budget_mapM (pass_budget M k) l).mono (by omega)
    · trivial
  | again | expose => exact budget_fail _ _
theorem wrap_ok (w : Top) (c : Cmd) (h : Use.Ok w) : Rets (fun r => Use.Ok r.2) (wrap K M k w c) := by
  cases c with
  | xof p => exact Cover.rets_bind _ fun _ => up_rets (Cover.rets_map _ fun _ => h)
  | make => exact up_rets ((hK k w).2 h)
  | sign g quick ext msg rnd =>
    simp only [wrap]
    split
    · split
      · exact h
      · refine Cover.rets_bind _ fun μ => Rets.map (p := fun l => l.length ≤ 1024) ?_ fun l hl e m =>
          (List.mem_cons.1 m).elim (fun z => by rw [z, List.length_map]; exact hl) (h e)
        cases z : w.memo.lookup (rnd, μ) with
        | none => rw [Option.elim_none]; exact Use.upTo_len ..
        | some l => exact (mapM_len _ l).mono fun r hr => hr ▸ h.look _ l z
    · exact h
  | again | expose => exact Cover.rets_fail _
theorem simulate_reads {q n : Nat} (hq : (down K A g).Budget Cmd.isXof q) (hn : (down K A g).Budget Cmd.isSign n) :
    (simulate K M k A g).Budget isRead (q + 4096 * n + 1) := by
  have bq : (QP.ofProg (down K A g) : AdvQ Join.unit).Budget Cmd.isXof 0 q := .ofProg hq
  have bn : (QP.ofProg (down K A g) : AdvQ Join.unit).Budget Cmd.isSign 0 n := .ofProg hn
  rw [simulate_eq]
  refine Prog.Budget.via (serve_budget M k) (Prog.Budget.bind (budget_viaK (wrap_budget K M k hK) (wrap_ok K M k hK)
    (Join.of_ofProg (bq.add (bn.scale 4096))) (t := {}) (fun _ m => absurd m List.not_mem_nil)) fun r => ?_) _
  exact (read_budget _ (Nat.le_refl 1)).bind (m := 0) fun _ =>
    up_budget (c' := Low.isReq) (fun _ => Nat.le_refl _) (Hop.Hard.claim_budget _ _ (fun _ => Nat.le_refl 0) r)

/-- S is the eager simulation, on down K A g. -/
theorem drawn_of (S : Adv → Env × Orc.Pad × Rho → List Fq → Orc (Sol × Book)) (R : Prog (Cmd × X) Ans Forgery → Nat → Red)
    (hS : ∀ A g M k e, fix e (simulate K M k A g) = S (down K A g) (envOf M k e, padOf e, k.ρ) k.t)
    (hd : ∀ A g M t, (R A g).dist M t = (Prog.coin (setUp (unifT Sb) M) fun x =>
      (S (down K A g) x t).bind (Signer.free x.1 M t)).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩)
    (hs : ∀ A g sb M t, (R A g).solve sb M t =
      ((Prog.coin (setUp (.pure sb) M) fun x => (S (down K A g) x t).map (·.1)).via (Quant.spare inH) []).map (·.1))
    (hh : ∀ A g M, (R A g).short M = (Prog.coin keyLaw fun s => .coin (setUp (unifT Sb) M) fun x =>
      (S (down K A g) x (tOf M s)).map (Signer.gap x.1 M (tOf M s))).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩)
    (hb : ∀ P q n x t, P.Budget Cmd.isXof q → P.Budget Cmd.isSign n → (S P x t).Budget (fun _ => 1) (q + n + 2))
    (hP : ∀ A g q m n, A.Budget (·.1.isXof) q → A.Budget (·.1.isMake) m → A.Budget (·.1.isSign) n →
      ∃ q', q' + 4096 * n + 3 ≤ all q m n ∧ (down K A g).Budget Cmd.isXof q' ∧ (down K A g).Budget Cmd.isSign n) : Drawn K R := by
  have f1 : ∀ A g M k e, fix e (decides K M k A g) =
      (S (down K A g) (envOf M k e, padOf e, k.ρ) k.t).bind (Signer.free (envOf M k e) M k.t) := fun A g M k e => by
    rw [decides, fix_bind, hS]; simp only [fix_free]
  have f2 : ∀ A g M k e, fix e (solves K M k A g) = (S (down K A g) (envOf M k e, padOf e, k.ρ) k.t).map (·.1) := fun A g M k e => by
    rw [solves, fix_map, hS]
  have f3 : ∀ A g M k e, fix e (shortens K M k A g) =
      (S (down K A g) (envOf M k e, padOf e, k.ρ) k.t).map (Signer.gap (envOf M k e) M k.t) := fun A g M k e => by
    rw [shortens, fix_bind, hS]; simp only [fix_gap]; rfl
  refine fun A g M => ⟨⟨?_, fun t => ⟨?_, fun sb => ?_⟩⟩, fun q m n a b c k => ?_⟩
  · rw [hh]
    have z := fun t => start_eq M Problems.PF.unifT_mass unif_again t (fun x => (S (down K A g) x t).map (Signer.gap x.1 M t))
      (shortens K M · A g) fun ρ e => f3 A g M ⟨ρ, t⟩ e
    exact (Prog.Alike.coin _ fun s => z (tOf M s)).out _
  · rw [hd]
    exact (start_eq M Problems.PF.unifT_mass unif_again t _ (decides K M · A g) fun ρ e => f1 A g M ⟨ρ, t⟩ e).out _
  · rw [hs]
    exact ((start_eq M (by simp [mass]) (pure_again sb) t _ (solves K M · A g) fun ρ e => f2 A g M ⟨ρ, t⟩ e).via _ _).map _
  · obtain ⟨q', l, hq, hn⟩ := hP A g q m n a b c
    have r := simulate_reads K M k A g hK hq hn
    have o := fun e => hb _ _ _ (envOf M k e, padOf e, k.ρ) k.t hq hn
    refine ⟨⟨(r.bind (m := 1) fun x => ?_).mono (by omega), fun _ => drawn_budget (fun _ => blank) fun e => ?_⟩,
      ⟨(Orc.budget_map r _).mono (by omega), fun _ => drawn_budget (fun _ => blank) fun e => ?_⟩,
      (r.bind (m := 1) fun x => ?_).mono (by omega), fun _ => drawn_budget (fun _ => blank) fun e => ?_⟩
    · unfold free
      split
      · trivial
      · exact Prog.Budget.bind (n := 0) (m := 1) (up_free _ fun _ => rfl) fun _ => Orc.budget_map (read_budget _ (Nat.le_refl 1)) _
    · rw [f1]
      refine ((o e).bind (m := 1) fun x => ?_).mono (by omega)
      unfold Signer.free
      split
      · trivial
      · exact ⟨Nat.le_refl 1, fun _ => trivial⟩
    · rw [f2]; exact (Orc.budget_map (o e) _).mono (by omega)
    · unfold gap
      split
      · exact Orc.budget_map (read_budget _ (Nat.le_refl 1)) _
      · trivial
    · rw [f3]; exact (Orc.budget_map (o e) _).mono (by omega)
omit hK

open Join in
theorem drawn_machine {ι : Type} {code : Entry → Lang.Proc} (F : Fine code) (tr : ι → Processor.Trs Entry) :
    Drawn (machine code tr) (reduceM code tr) := by
  refine drawn_of _ (fun k w => ⟨(Hop.Hard.make_budget (env (fun _ _ => 0) k blank) (fun _ => []) k (a := 0) (fun _ => Nat.le_refl 0) w).mono (by split <;> exact Nat.le_refl 0),
    Use.wrap_ok (fun _ => []) k (env (fun _ _ => 0) k blank) w .make⟩) Signer.simulate _ (fun A g M k e => ?_) (fun _ _ _ _ => by rw [down_machine]; rfl)
    (fun _ _ _ _ _ => by rw [down_machine]; rfl) (fun _ _ _ => by rw [down_machine]; rfl) (fun P q n x t a b => ?_) fun A g q m n a b c => ?_
  · rw [simulate_eq, fix_serve, fix_bind, fix_via]
    simp only [fix_machine, fix_claimed, Signer.simulate, xa_envOf]
  · have z := Hop.Hard.simulate_budget (A := (QP.ofProg P : AdvQ unit)) (.ofProg a) (.ofProg b) x t
    rw [simulate_ofProg] at z
    exact of_ofProg z
  · have z := one_ofProg _ _ g ▸ (bud_ofProg (G := unit) (through_budget (toMachine tr) a) (through_budget _ b)
      (through_budget _ c)).one (fine_opened F) g
    rw [down_machine]
    exact ⟨_, by unfold all; omega, of_ofProg z.xof, of_ofProg z.sign⟩
open Join in
theorem drawn_leaky : Drawn leaky Leaky.reduce := by
  refine drawn_of _ (fun k w => ⟨?_, Leaky.Count.wrap_ok (fun _ => []) k (env (fun _ _ => 0) k blank) w .make⟩) Leaky.simulate _ (fun A g M k e => ?_)
    (fun _ _ _ _ => by rw [down_leaky]; rfl) (fun _ _ _ _ _ => by rw [down_leaky]; rfl) (fun _ _ _ => by rw [down_leaky]; rfl)
    (fun P q n x t a b => ?_) fun A g q m n a b c => ?_
  · exact (Leaky.H.make_budget (env (fun _ _ => 0) k blank) (fun _ => []) k (a := 0) (fun _ => Nat.le_refl 0) w).mono (by split <;> exact Nat.le_refl 0)
  · rw [simulate_eq, fix_serve, fix_bind, fix_via]
    simp only [fix_leaky, fix_claimed, Leaky.simulate, xa_envOf]
  · have z := Leaky.H.simulate_budget (A := (QP.ofProg P : AdvQ unit)) (.ofProg a) (.ofProg b) x t
    rw [Leaky.J.simulate_ofProg] at z
    exact of_ofProg z
  · have z := Leaky.J.one_ofProg (A.mapQ Prod.fst) g ▸ Leaky.J.bud_one (bud_ofProg (G := unit) (Cover.budget_mapQ (fun _ => Nat.le_refl _) a)
      (Cover.budget_mapQ (fun _ => Nat.le_refl _) b) (Cover.budget_mapQ (fun _ => Nat.le_refl _) c)) g
    rw [down_leaky]
    exact ⟨_, by unfold all; omega, of_ofProg z.xof, of_ofProg z.sign⟩

/-- The bound holds for the reductions that draw entries as they read them. -/
theorem secure_of {K : Kind X} {R} (h : Drawn K R) {run off} (s : Secure run off R) : Secure run off (red K) := fun strong A q m n z a b c => by
  have e : ∀ g, (R A g).adv strong = (red K A g).adv strong := fun g => by
    unfold Red.adv Problems.advMLWE Problems.succSTM succMSIS Dist.Pr
    have y : ∀ sb M t (f : Sol → Prog Bytes Y Bool), Eqv ((((R A g).solve sb M t).bind f).out Problems.sysH)
        ((((red K A g).solve sb M t).bind f).out Problems.sysH) := fun sb M t f => Prog.Alike.out (fun _ st s G => by
      rw [Prog.E_run_bind, Prog.E_run_bind]; exact ((h A g M).1.2 t).2 sb _ st s _) _
    have d : ∀ M t G, ((R A g).dist M t).E G = ((red K A g).dist M t).E G := fun M t => ((h A g M).1.2 t).1
    have u : ∀ M G, ((R A g).short M).E G = ((red K A g).short M).E G := fun M => (h A g M).1.1
    unfold Eqv at y
    simp only [d, u, y]
  refine ⟨by simpa only [e] using (s strong A q m n z a b c).1, fun g sb M t => Orc.budget_map (Prog.Budget.via (c := fun _ => 1) (fun τ p => ?_)
    (T := start (fun c => .pure (sb c)) t (solves K M · A g)) ?_ _) _⟩
  · unfold Quant.spare
    split
    · exact ⟨Nat.le_refl 1, fun _ => trivial⟩
    · exact fun _ _ => trivial
  · exact fun ρ _ => ((h A g M).2 q m n a b c ⟨ρ, t⟩).2.1.2 _
end MlDsa.Signer.Lazy
