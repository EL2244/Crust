import Gyre.Records.Witness.TypedWins
import Gyre.Records.Witness.Givers
import Gyre.Records.Proof.TypedSame
/-! # Controls: forged gifts set the mark of the wider game on typed inputs, and few gifts never do

No run here sets the mark by a false dealing, the case for which the term for luck pays. `Path`, which `few_never` names, is defined in
`Gyre.Keyed.Proof.Walk`. -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Suite)
open Gyre.Reshare.Witness (honest mem_honest)
open Gyre.Keyed (Digest Path dist)
open Gyre.Records.Givers (OnDegree)
open Gyre.Records.Witness (chance_pos)
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {b : Book p.N π}

omit [Inhabited π.kem.EK] in
/-- On the real service a valid signature passes, whether or not the party has made it. -/
theorem gives_forged (real : ¬ w.ideal) {c : Record p π} {i u x} (hv : c.vk i = some (w.z.public i)) :
    Gives w b (signedBy w.enc c i u x (some (w.on i u x))) True := (gives_hash x).bind <| by
  rw [checked, Option.elim_some]
  split <;> rename_i k
  · exact Gives.pure (eq_true ⟨_, hv, w.checks ..⟩)
  · exact ends_use (.verify i (w.enc (u, w.hash x)) (w.on i u x)) fun b₁ l => ⟨(_, b₁), (PMF.mem_support_pure_iff ..).2 rfl, l.self,
      (if_neg k).trans (eq_true ⟨w.checks .., fun h => (real h).elim⟩)⟩
/-- Some move makes the newcomer read any values `v` in the name of the old members, and the mark then says whether they disagree. -/
theorem step_marks (real : ¬ w.ideal) {s : State p π} {o j} {who R : Record p π} (hs : Seeded w s.seeds b) (own : Listed w s.seeds b o who)
    (new : Listed w s.seeds b (some (w.purpose who)) R) (par : R.parent = w.record who) (fit : who.com.Fit) (hj : j ∈ honest R.com) (v : Party p → Fq) :
    ∃ mv, ∀ m, Ends w b (fun y _ => y.2.2 = (m ∨ ¬ OnDegree who.com fun i =>
      if i ∈ who.com.members then some (List.ofFn fun _ : Fin (5 * 256) => v i) else none))
      (Givers.marked w.enc w.mat Γ H E w.z.public (.inr mv) (s, m)) := by
  obtain ⟨hm, hc⟩ := mem_honest.1 hj
  have mem := new.drawn j hm hc
  obtain ⟨n, hn⟩ := List.getElem?_of_mem mem
  obtain ⟨lt, key, -⟩ := hs n _ hn
  let ct := (π.wrap default 0).1
  let g (i : Party p) : Gift π := (ct, fun k => v i + nth (w.g (.give (w.opens ⟨n, lt⟩ ct) ct 0 0 (num who.com i) (num R.com j))) k)
  let d (i : Party p) := (everyone R.com).map fun _ => w.hash (.gift (g i))
  let task := w.hash (.task (.reshare R.origin 0) (w.record who) (some (w.hash (.key 0 0))) (some (w.record R)))
  let good (i : Party p) := if i ∈ who.com.members then some (d i, g i) else none
  refine ⟨.receive j who.toSheet (0, 0) R.toSheet (w.links R) 0 0
    (fun i => if i ∈ who.com.members then some (d i, w.on i .given (.given task 0 0 (d i)), g i) else none) 0, fun m => ?_⟩
  unfold Givers.marked
  dsimp only
  rw [own.seated, new.seated]
  refine Ends.bind (Q := fun a _ => ∃ x ∈ a, x.slot = ⟨n, lt⟩ ∧ x.gifts = good ∧ x.held.party = j) ?_ ?_
  · unfold welcome
    refine (gives_named _).bind ((gives_named _).bind ?_)
    simp only [hs.slot_eq mem key.symm]
    refine new.checks.bind ?_
    rw [if_neg (not_not.2 ⟨par, hm, own.ok, fit, trivial⟩)]
    refine (gives_hash _).bind ((gives_hash _).bind ((Gives.each (v := good) fun i => ?_).bind ((gives_hash _).bind
      (Ends.pure fun _ _ => ⟨_, rfl, rfl, rfl, rfl⟩))))
    simp only [good]; split; swap; · exact Gives.pure rfl
    rename_i x
    refine (gives_hash _).bind ((gives_forged real (own.vk i x)).bind (Gives.pure (if_pos ⟨x, trivial, ?_⟩)))
    have : j ∈ everyone R.com := mem_everyone.2 hm
    simp only [d, List.getElem?_map, List.getElem?_idxOf this, Option.map_some]
  rintro _ b' - ⟨⟨_, _, k, _⟩, rfl, rfl, rfl, e⟩
  refine (Gives.each (v := fun i => if i ∈ who.com.members then some (List.ofFn fun _ : Fin (5 * 256) => v i) else none) fun i => ?_).bind ?_
  · simp only [good]; split; swap; · exact Gives.pure rfl
    refine (gives_decaps ..).bind ((gives_ask (.give ..)).bind (Gives.pure ?_))
    simp only [g, add_sub_cancel_right]
  split
  · exact Ends.map (Ends.map ((ends_sign (e ▸ hc) _ _).imp fun _ _ _ _ => rfl))
  · exact Ends.pure fun _ _ => rfl
theorem marked_snoc {enc mat pub} (l : List (Move p π)) (mv s) : (plays (l ++ [mv])).serve (Givers.marked enc mat Γ H E pub) s =
    (plays l).serve (Givers.marked enc mat Γ H E pub) s >>= fun r => (fun y => (r.1 ++ [y.1], y.2)) <$> Givers.marked enc mat Γ H E pub (.inr mv) r.2 := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    show (Givers.marked enc mat Γ H E pub (.inr a) s >>= fun y => ((y.1 :: ·) <$> plays (l ++ [mv])).serve _ y.2) =
      (Givers.marked enc mat Γ H E pub (.inr a) s >>= fun y => ((y.1 :: ·) <$> plays l).serve _ y.2) >>= _
    simp only [serve_map, ih, LawfulMonad.bind_assoc, _root_.map_bind, _root_.bind_map_left, Functor.map_map, List.cons_append]
/-- The values 0, 0, 1 at the three honest members of the first committee lie on no line. -/
theorem off_degree : ¬ OnDegree (first (Γ := Γ)) fun i =>
    if i ∈ first.members then some (List.ofFn fun _ : Fin (5 * 256) => if i = 2 then 1 else 0) else none := fun ⟨P, hP⟩ => by
  have val (i : Party (ten Γ)) (hi : i ∉ (ten Γ).C) (hm : i ∈ first.members) : first.at (P 0) i = if i = 2 then 1 else 0 :=
    ((hP 0).2 i hi _ (if_pos hm)).trans (by rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; rfl)
  have out : ∀ i ∈ ({0, 1, 2} : Finset (Fin 10)), i ∉ ({8, 9} : Finset (Fin 10)) := by decide
  have zero := first_ok.poly_unique (K := {0, 1}) (by simp [first, row, Finset.subset_iff])
    (show 1 + 1 ≤ #({0, 1} : Finset (Fin 10)) by decide) (hP 0).1 (Reshare.Committee.cut_zero _) fun i hi => by
    rcases (by simpa using hi : i = 0 ∨ i = 1) with rfl | rfl
    · exact (val 0 (out 0 (by decide)) (by simp [first, row])).trans (by simp [Reshare.Committee.at])
    · exact (val 1 (out 1 (by decide)) (by simp [first, row])).trans (by simp [Reshare.Committee.at])
  have := val 2 (out 2 (by decide)) (by simp [first, row])
  rw [zero] at this
  simp [Reshare.Committee.at] at this
/-- Control. Equal vectors agree, so by `step_marks` they leave the mark as it was. -/
theorem on_degree (c : Reshare.Committee p) (D : Finset (Party p)) (u : Vec 5 Fq) : OnDegree c fun i => if i ∈ D then some (List.ofFn u) else none := by
  refine ⟨fun k e => if e = 0 then u k else 0, fun k => ⟨funext fun e => ?_, fun i _ v hv => ?_⟩⟩
  · by_cases h : e = 0 <;> simp [Reshare.Committee.cut, h]
  · have hv' : List.ofFn u = v := by
      by_cases c : i ∈ D
      · exact Option.some.inj ((if_pos c).symm.trans hv)
      · exact absurd ((if_neg c).symm.trans hv) nofun
    rw [← hv', List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k.2), List.getElem_ofFn]
    simp [Reshare.Committee.at]
/-- Control. On the real service, two committees draw their link keys, and an adversary that guesses the signatures of honest givers makes a newcomer read
vectors that disagree. -/
theorem marks_run {z : Seeds (ten Γ).N π} (hz : Records.Witness.Fine z) (hi : z.public.Injective) (hs : 8 ≤ π.slots) {e : π.kem.EK} (he : ∀ a, (z.kem a).1 ≠ e)
    (enc mat H E out) : ∃ l : List (Move (ten Γ) π), l.length ≤ 9 ∧ 0 < chance (ten Γ).C False (Givers.flagged enc mat Γ H E (script l out)) := by
  obtain ⟨w, hw, rfl, hg, rfl, rfl⟩ := scene hz False (table first second 0 0 0 0) enc mat
  have b := both_ten (Γ := Γ) hs
  have st := seated_ten hi
  have := b.slots
  obtain ⟨c₀, h₀, n₀⟩ : ∃ c : Cfg w Γ H E, c.s = empty ∧ c.log.length = 0 := ⟨.start, rfl, rfl⟩
  obtain ⟨d, k₁, a₁, s₁, -, -, n₁, u₁, l₁, -⟩ := makes_record (T := ∅) c₀ (by rw [h₀]; nofun) [] 0 none b.ok₁ b.one₁ st.1 (by rw [h₀]; nofun)
    (by rw [h₀]; show 0 + _ ≤ _; omega) (fun _ => e) (fun i hi j hj _ => card_le_one.1 b.few₁ i hi j hj) fun _ _ a x => (he a x).elim
  rw [h₀] at n₁ u₁
  set R := w.sheet [] 0 (w.parent none) first k₁
  obtain ⟨c, k₂, a₂, s₂, -, -, -, -, l₂, -⟩ := makes_record (T := ∅) d s₁ [0] 0 (some (w.purpose R, R.links)) b.ok₂ b.one₂ st.2
    (fun x hx y => by
      rw [((u₁ x hx).resolve_left nofun).1] at y
      simp only [R, Scene.purpose, Scene.sheet, Scene.aim, Scene.hash, hg, table] at y
      exact absurd (congrFun y 0) (by decide))
    (by rw [n₁]; show 0 + _ + _ ≤ _; omega) (fun _ => e) (fun i hi j hj _ => card_le_one.1 b.few₂ i hi j hj) fun _ _ a x => (he a x).elim
  obtain ⟨j, hj⟩ := b.some
  obtain ⟨mv, step⟩ := step_marks (Γ := Γ) (H := H) (E := E) (hw ▸ id) s₂ (l₁.mono a₂.seeds a₂.book) l₂ rfl (b.few₁.trans b.one₁) hj
    fun i => if i = 2 then 1 else 0
  obtain ⟨l, lg, n⟩ := (a₁.trans a₂).log
  have run := c.occurs
  rw [← Givers.serve_same _ (empty, False)] at run
  obtain ⟨⟨⟨o, s, m⟩, b'⟩, hr, x⟩ := mem_lawWith_map.1 run
  cases x
  have last := step m
  unfold Ends at last
  obtain ⟨r, hr', -, mark⟩ := last _ c.tidy
  obtain ⟨T, hT⟩ := Keyed.Witness.occurs (ν := In.law) (fun x => by cases x <;> exact PMF.mem_support_uniformOfFintype _) _ (fun _ => none) nofun _ _
    (marked_snoc _ mv _ ▸ mem_lawWith_seq.2 ⟨_, hr, mem_lawWith_map.2 ⟨r, hr', rfl⟩⟩)
  refine ⟨c.log.map (·.1) ++ [mv], ?_, (congrArg (fun i => 0 < chance (ten Γ).C i _) hw).mp
    (chance_pos hz.drawn (r := (r.1.2.2, r.2)) ?_ (mark.mpr (.inr off_degree)))⟩
  · rw [honest_first, honest_second] at n
    simp only [lg, List.length_append, List.length_map, n₀, List.length_singleton]; omega
  simp only [Givers.flagged, script, aside, serve_map, Functor.map_map]
  exact mem_lawWith_map.2 ⟨_, hT, rfl⟩
set_option exponentiation.threshold 300 in
/-- The control on the toy primitives, with no premise left. The adversary meets the premises of the claims. -/
theorem toy_marks (Γ : Suite) (mat H E) : ∃ (enc enc₀ : _) (𝒜 : Adversary (ten Γ) (toy 8)) (Q a : ℕ),
    Fair (ten Γ) (toy 8) enc enc₀ mat Γ H E 𝒜 Q a ∧ 0 < chance (ten Γ).C False (Givers.flagged enc mat Γ H E 𝒜) := by
  obtain ⟨⟨enc, h⟩, enc₀, h₀⟩ := encodes (p := ten Γ) (π := toy 8)
  obtain ⟨l, len, pos⟩ := marks_run (Γ := Γ) (toy_fine (by decide) (show 6 ≤ 128 by decide)) (toy_apart (show 10 ≤ 256 by decide)) le_rfl
    (toy_other (by decide) _) enc mat H E (0, [], ⟨[], 0, fun _ => false⟩)
  exact ⟨enc, enc₀, _, _, _, fair_plays _ _ _ _ _ (show 10 ≤ 2 ^ 20 by decide) (show 2 ^ 23 ≤ 2 ^ 24 by decide) (show 8 ≤ 2 ^ 40 by decide)
    (show 6 ≤ 2 ^ 20 by decide) (show 6 ≤ 128 by decide) rfl h h₀ _ _
    (len.trans ((by decide : 9 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) (by decide)))), pos⟩
omit [Inhabited π.kem.EK] in
theorem any_path {β : Type} (c : Code p π β) : Path (fun _ => True) (fun _ _ => True) (fun _ => True) c := by
  induction c with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨trivial, fun r _ => ih r⟩
/-- Control. Whatever the service and the oracle answer, a hand-over with at most `f + 1` gifts under honest names does not set the mark. -/
theorem few_never {enc mat pub} (s : State p π) (j who key c links sid V gifts n)
    (h : #{i | i ∉ p.C ∧ i ∈ (Sheet.seated pub who).com.members ∧ (gifts i).isSome} ≤ who.f + 1) :
    Path (fun _ => True) (fun _ _ => True) (fun y => ¬ y.2.2)
      (Givers.marked enc mat Γ H E pub (.inr (.receive j who key c links sid V gifts n)) (s, False)) := by
  simp only [Givers.marked]
  refine Path.bind (mid := fun a => ∀ x ∈ a, (Sheet.seated pub who).com.Ok ∧
    ∀ i, (x.gifts i).isSome → i ∈ (Sheet.seated pub who).com.members ∧ (gifts i).isSome) ?_ fun a ha => ?_
  · unfold welcome
    refine (any_path _).bind fun _ _ => (any_path _).bind fun _ _ => ?_
    dsimp only
    split
    swap; · exact nofun
    refine (any_path _).bind fun _ _ => ?_
    split
    · exact nofun
    rename_i hk
    have ok := (not_not.1 hk).2.2.1
    refine (any_path _).bind fun _ _ => (any_path _).bind fun _ _ => ?_
    refine Path.bind (Path.each (P := fun i (o : Option (List Digest × Gift π)) => o.isSome →
      i ∈ (Sheet.seated pub who).com.members ∧ (gifts i).isSome) fun i => ?_) fun good hg => (any_path _).bind fun _ _ => ?_
    · cases e : gifts i with
      | none => exact nofun
      | some g =>
        refine (any_path _).bind fun _ _ => (any_path _).bind fun _ _ => ?_
        show Option.isSome (ite _ _ _) = true → _
        split
        · rename_i x; exact fun _ => ⟨x.1, rfl⟩
        · exact nofun
    · rintro x ⟨⟩; exact ⟨ok, hg⟩
  cases a with
  | none => exact id
  | some a =>
    obtain ⟨ok, ha⟩ := ha a rfl
    refine Path.bind (Path.each (P := fun i (o : Option (List Fq)) => o.isSome → (a.gifts i).isSome) fun i => ?_) fun got hg => ?_
    · cases e : a.gifts i with
      | none => exact nofun
      | some g => exact (any_path _).bind fun _ _ => (any_path _).bind fun _ _ => fun _ => rfl
    have on : OnDegree (Sheet.seated pub who).com got := Records.Witness.few _ ok got (fun i x => (ha i (hg i x)).1)
      ((card_le_card fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact ⟨hi.1, ha i (hg i hi.2)⟩).trans h)
    split
    exacts [(any_path _).map fun _ _ => by simp [on], by show ¬ _; simp [on]]
end Gyre.Records.Typed.Witness
