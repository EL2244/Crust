import Ogive.Proof.Pairs.KeepCommitBase
/-! # Take keeps the invariant -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow)
open Ogive.Pairs.Front (InB)
section
variable {Z α β : Type} {V : Z → Type} (G : (z : Z) → V z)
theorem asked_optionBind (p : OptionT (Prog Z V) α) (f : α → OptionT (Prog Z V) β) :
    asked G (p >>= f).run = ((eval G p.run).elim [] fun a => asked G (f a).run) ++ asked G p.run := by
  refine (asked_bind G p.run _).trans (congrArg (· ++ _) ?_)
  cases eval G p.run <;> rfl
/-- A loop that does not refuse calls the points of each pass. -/
theorem asked_optionEach {n : ℕ} {x : Fin n → OptionT (Prog Z V) α} (h : ∀ i, (eval G (x i).run).isSome) (i : Fin n) :
    asked G (x i).run ⊆ asked G (each n x).run := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h 0)
    simp only [each, asked_optionBind, e, Option.elim_some]
    cases i using Fin.cases with
    | zero => exact List.subset_append_right _ _
    | succ i => exact fun _ m => List.mem_append_left _ (List.mem_append_right _ (ih (fun i => h i.succ) i m))
end
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' : Trace slots Γ}
  {σ : State slots Γ} {t t' : Shadow (.pairs slots) Γ} {i : Γ.Party} {k : Keeper slots Γ} {pid : Hash} {b K : ℕ} {P : Pool slots Γ} {cm : Fin 4 → Hash} {sum : Fin 64 → Γ.ρ.Wrap} {ct : Hash}
  {sd : Fin 4 → Salt} {pad : Fin 4 → Fin 64 → Γ.ρ.Half}
theorem asked_take (hP : k.pools pid = some P) (hb : k.blocks (pid, b) = some (.opened K cm sum ct)) (h : takenPads g pid P.S b K cm sd = some pad) (l : Fin 4) :
    onH (.commit pid b K (P.S l) (sd l)) ∈ asked g (takeBlock k pid b K sd) := by
  have d := takenPads_digest h
  simp only [takeBlock, orElse, asked_map, asked_optionBind, eval_need, hP, hb, Option.elim_some, eval_test, if_true]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (asked_optionEach g (fun l => ?_) l ?_)))
  · simp only [eval_optionBind, eval_up, eval_H, Option.bind_some, eval_test, (d l).1, if_true, eval_need, (d l).2, Option.isSome_some]
  · rw [asked_optionBind]; exact List.mem_append_right _ (by simp [up, OptionT.lift, OptionT.mk, OptionT.run, Ogive.H])
theorem mem_blockOf {toss y} (m : y ∈ blockOf (f := .pairs slots) pid toss b K sum ct pad) : ∃ j : Fin 64, j.val < K ∧ y = ⟨pid, b + j, toss, sumAt (slots := slots) sum pad j, ct⟩ := by
  simp only [blockOf, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at m
  obtain ⟨j, h, rfl⟩ := m; exact ⟨j, h, rfl⟩
/-- A string that opens the digest of a place of B is the true one, and its cell was written. -/
theorem true_sd (c : Clean ℓ g v) {S : Seats slots Γ} {p : Fin 4} {x : Salt} (m : .make (.com pid S p b K) ∈ ℓ) (h : Heard ℓ (.commit pid b K (S p) x))
    (e : (g (onH (.commit pid b K (S p) x))).1 = (v (.com pid S p b K)).1) : x = v (.tag pid b K (S p)) ∧ ¬ Shut ℓ (.com pid S p b K) := by
  obtain ⟨z, n⟩ := c.bound pid S p b K _ m h (congrArg (fun d => some (Sum.inr d)) e)
  refine ⟨?_, n⟩
  simp only [Hd.point, Sum.inr.injEq, Sum.inl.injEq, Ogive.Point.commit.injEq, true_and] at z
  exact z
/-- A Take that passes at a party of B finds its block complete and extractable. -/
theorem ready_of_take (I : Inv a s rest g v ℓ σ t) (i₀ : ℓ ⊆ ℓ') (new : ∀ l, .unlock l ∈ ℓ' → .unlock l ∈ ℓ) (c : Clean ℓ' g v) (hB : InB i) (hP : (σ.keepers i).pools pid = some P)
    (hb : (σ.keepers i).blocks (pid, b) = some (.opened K cm sum ct)) (h : takenPads g pid P.S b K cm sd = some pad)
    (heard : ∀ l, Heard ℓ' (.commit pid b K (P.S l) (sd l))) (j : Fin 64) (hj : j.val < K) :
    (pid, b + j) ∈ t.ready ∧ Has ℓ' (.summed pid (b + j) (sumAt (slots := slots) sum pad j)) := by
  have d := takenPads_digest h
  obtain ⟨C, o⟩ := I.blocks.opened i pid b K cm sum ct P hb hP
  have sd_of {q l} (m : Has ℓ (.opens (P.S q) l pid b K ct)) : .make (.com pid P.S q b K) ∈ ℓ ∧ sd q = v (.tag pid b K (P.S q)) ∧ ¬ Shut ℓ' (.com pid P.S q b K) := by
    obtain ⟨-, -, -, S, p, cm', sum', e, -, C', e', m'⟩ := I.blocks.opens _ _ _ _ _ _ m
    obtain ⟨-, rfl, -, -, rfl, -⟩ := Content.unique c (C'.mono i₀) (C.mono i₀)
    obtain rfl := seated_injective C.1.1 e
    exact ⟨m'.1, true_sd c (i₀ m'.1) (heard p) ((d p).1.trans e')⟩
  obtain ⟨l, o⟩ := o hB
  obtain ⟨-, e, -⟩ := I.pools.pool i pid P hP
  subst e
  obtain ⟨m, -, n⟩ := sd_of o
  obtain ⟨cm', sum', ct', C', both, x⟩ := I.blocks.done pid P.S P.p b K m fun u => n ⟨i₀ u.1, fun l w => u.2 l (new l w)⟩
  obtain ⟨e, q⟩ : ∃ e, P.p = inB Γ e := (eq_inB.1 ((seated_inB C.1.1).1 hB)).elim (⟨0, ·⟩) (⟨1, ·⟩)
  obtain rfl : ct = ct' := (c.sound.opens_block (i₀ o) (i₀ (q ▸ both e))).2
  obtain ⟨-, -, -, -, rfl, rfl⟩ := Content.unique c (C'.mono i₀) (C.mono i₀)
  rcases x with ⟨sd', pad', hA, hB', h', r⟩ | ⟨e, x | ⟨y, x, x', x''⟩⟩
  · have : sd' = sd := funext fun q => by
      by_cases u : groupOf q = hidden Γ
      · obtain ⟨e, rfl⟩ : ∃ e, q = inB Γ e := (eq_inB.1 u).elim (⟨0, ·⟩) (⟨1, ·⟩)
        exact (hB' e).trans (sd_of (both e)).2.1.symm
      · obtain ⟨e, rfl⟩ : ∃ e, q = inA Γ e := (eq_inA.1 u).elim (⟨0, ·⟩) (⟨1, ·⟩)
        exact c.commit (i₀ (hA e)) (heard _) ((takenPads_digest h' _).1.trans (d _).1.symm)
    subst this
    obtain rfl := Option.some.inj (h'.symm.trans h)
    exact ⟨(r j hj).1, i₀ (r j hj).2⟩
  · exact (c.void _ _ _ _ _ _ (i₀ x) (heard _) (d _).1).elim
  · obtain rfl := c.commit (i₀ x) (heard _) (x'.trans (d _).1.symm)
    rw [(d _).2] at x''; cases x''
theorem keepsTake : KeepsTake := by
  rintro slots Γ a s g v - (_ | (_ | _ | _ | _ | _ | ⟨i, pid, b, K, sd⟩ | _ | _ | _)) σ₀ ⟨σ, t⟩ ℓ p h c <;> try exact p.elim
  refine safe_at (σ := σ) (t := t) (i := i) (step := fun k => run (takeBlock k pid b K sd)) ?_
  refine (keeps_run (i := i) (step₀ := fun k => takeBlock k pid b K sd) h c (takeBlock_map ..) (noDraw_takeBlock ..) ((askable_take b K sd).asked g)
    (fun k => ?_) fun rest k c' => ?_)
  · have e := (h.idle k).2.2.1 i
    rw [eval_takeBlock_none g _ pid sd (.inl (by rw [e]; rfl)), e]
    simp only [setBlock, empty, update_eq_self_iff.2 rfl]
  have clear : Acts (Deed a s rest g v ((asked g (takeBlock (σ.keepers i) pid b K sd)).map .pub ++ ℓ) (σ.put i (eval g (takeBlock (σ.keepers i) pid b K sd)).2)
      (grown g t (asked g (takeBlock (σ.keepers i) pid b K sd))) i) (σ.keepers i) ((σ.keepers i).setBlock (pid, b) none) := .one (m := .clear _) trivial trivial
  by_cases n : (σ.keepers i).pools pid = none ∨ ∀ cm sum ct, (σ.keepers i).blocks (pid, b) ≠ some (.opened K cm sum ct)
  · have e := eval_takeBlock_none g (σ.keepers i) pid sd n
    exact (congrArg Prod.snd e).symm ▸ clear
  push Not at n
  obtain ⟨hP, cm, sum, ct, hb⟩ := n
  obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 hP
  have e := eval_takeBlock g (σ.keepers i) pid sd hP hb
  rcases u : takenPads g pid P.S b K cm sd with _ | pad <;> rw [u] at e
  · exact (congrArg Prod.snd e).symm ▸ clear
  have I := h.inv rest k
  have heard (l : Fin 4) : Heard ((asked g (takeBlock (σ.keepers i) pid b K sd)).map .pub ++ ℓ) (.commit pid b K (P.S l) (sd l)) :=
    List.mem_append_left _ (List.mem_map_of_mem (asked_take hP hb u l))
  have i₀ := List.subset_append_right ((asked g (takeBlock (σ.keepers i) pid b K sd)).map Op.pub) ℓ
  refine (congrArg Prod.snd e).symm ▸ Acts.one (m := .take (pid, b) (blockOf pid P.toss b K sum ct pad)) ⟨K, cm, sum, ct, P, hb, hP, fun y m => ?_⟩ fun y m => ?_ <;>
    obtain ⟨j, hj, rfl⟩ := mem_blockOf m
  · exact ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hj _, rfl, rfl⟩
  refine ⟨⟨P.S, (I.pools.pool i pid P hP).2.2.2, b, K, cm, sum, sd, pad, j, (I.blocks.opened i pid b K cm sum ct P hb hP).1.mono i₀, hj, rfl, heard, u, rfl⟩,
    fun hB => ready_of_take I i₀ (fun l m => (List.mem_append.1 m).resolve_left (by simp)) c' hB hP hb u heard j hj⟩
end Ogive.Pairs.Sym
