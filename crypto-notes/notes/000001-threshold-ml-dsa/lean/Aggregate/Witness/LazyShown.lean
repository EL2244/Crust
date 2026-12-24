import Aggregate.Witness.Threshold
/-! Controls for entries on demand with the premise at each table, for counts of salts and for the threshold reading. -/
noncomputable section
namespace Aggregate.Witness
open Classical Common Common.Threshold Form Silent

/-- The proof that carries the digits meets both premises on the proof system of the form that shows the digest. -/
theorem shownPremises (X b) (addr : Bytes → Bool) : let S := plain (Signed X b)
    (∀ x w, S.rel x w → ∃ digits, Signed X b x digits) ∧ ∀ T s, ((shownForm X b addr S).at T s).Extracts 0 :=
  ⟨fun _ w h => ⟨w, h⟩, Lazy.Proof.extracts_at (F := shownForm X b addr _) (plain_extracts _)⟩

/-- A form with one list to register. -/
abbrev listed : Form (toy True) (noDigest Unit) := { lax with List' := Unit, hashed := fun _ => False, admitted := ⊤ }
/-- An adversary that registers the list once takes one salt, and the count cannot be lowered. -/
theorem oneSalt : let B : Lazy.Reader listed 1 := fun _ _ => .ask (.inl (.inl (.register ()))) fun _ => .ret ([], ())
    B.Registers 1 ∧ B.Salts (fun _ => []) 1 ∧ ¬ B.Salts (fun _ => []) 0 := by
  intro B
  have h : B.Registers 1 := fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  refine ⟨h, Lazy.Proof.salts B h, fun h0 => ?_⟩
  have := h0 Unit (fun _ => Unit) (fun _ => true) (fun _ => ((), ())) () (fun _ => .ret ()) (fun _ _ => .ret none)
    (fun _ => call ()) (fun _ => trivial) (fun _ _ => trivial) fun _ => ⟨le_rfl, fun _ => trivial⟩
  simp only [Lazy.run, B, bind_eq, serve_ask, keeps, map_eq, call_bind, ask_bind, ret_bind, Lazy.parties, host,
    if_false] at this
  exact absurd this.1 (by decide)

/-- A form that admits a message under the hashed salt of its one list alone. -/
abbrev salty : Form (toy True) (noDigest Unit) :=
  ⟨Unit, Bytes × Bool, Unit, Bool, plain fun _ (_ : Unit) => True, ⊤, fun _ l o => ((), o.2) ∈ l, fun _ _ _ => (),
    fun o => [((), o.1)], fun _ _ => (), fun _ _ => {()}, fun _ _ _ => (), fun _ _ s => s⟩
/-- One party with the threshold 1, and the forger that asks for the salt and adds `flip` to it. -/
abbrev saltModel (encode) : Model (hashing (F := salty) 1 (fun _ => some ⟨(), trivial⟩) (fun _ => []) encode false) :=
  .adaptive fun c => c.T - 1
@[inherit_doc saltModel] abbrev asking (encode) (flip : Bool) :
    Threshold.Adversary (hashing (F := salty) 1 (fun _ => some ⟨(), trivial⟩) (fun _ => []) encode false)
      (Forgery (types salty 1 Bool)) := fun _ => .ask (.oracle (.inl (.inr ⟨(), trivial⟩))) fun σ =>
  .ret ⟨⟨(1, {()}), 1, {()}, ()⟩, [], (text (Γ := toy True) encode false (1, {()}) {()} [], xor σ flip), ()⟩
/-- The forger of the weak scheme wins under the hashed salt and loses under the other, so the check reads the salt hash. The
premises of the claim hold, and the reduction forges the aggregate. -/
theorem readingControls (encode) (he : Function.Injective encode) :
    let goal := (saltModel encode).unanswered 1
    (saltModel encode).adv (.random uniform) ∅ goal (asking encode false) = 1 ∧
    (saltModel encode).adv (.random uniform) ∅ goal (asking encode true) = 0 ∧
    1 ≤ advantage (reduceReading (saltModel encode) ∅ (asking encode false)).whole.machine := by
  intro goal
  have run (flip : Bool) : (saltModel encode).adv (.random uniform) ∅ goal (asking encode flip) =
      (ind (flip = false)).toReal := by
    rw [Model.adv, Silent.Proof.random_wp]
    simp only [goal, Model.game, Model.play, Model.answer, Model.unanswered, Model.forged, Model.valid, salted, Lazy.look,
      Option.elim, bind_eq, pure_eq, map_eq, serve_bind, serve_inside, inside_closed, wp_bind, wp_ret, sample_bind,
      serve_draw, wp_draw, serve_ret, serve_ask, serve_call, call_bind, keeps, Function.update_self, Prog.via,
      Finset.toList_empty, List.map_nil]
    refine congrArg _ ((congrArg _ (funext fun keys => ?_)).trans (wp_const _ _))
    refine (tsum_congr fun s => congrArg _ ((tsum_congr fun σ => congrArg _ (congrArg ind (a₂ := flip = false)
      (propext ?_))).trans
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]))).trans
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    refine ⟨fun h => by cases flip <;> cases σ <;> simp_all, fun h => ?_⟩
    subst h
    have honest : (saltModel encode).Honest ⟨(pub keys, s), []⟩ ⟨(1, {()}), 1, {()}, ()⟩ () := by
      simp [Model.Honest, Log.Party, Log.Corrupt]
    refine ⟨⟨⟨⟨trivial, by cases σ <;> simp⟩, by simp [signers, Meets]⟩, .inl rfl, fun h hh => ?_⟩, fun h hl => ?_⟩
    · have : h = ⟨(1, {()}), 1, {()}, ()⟩ := by
        induction hh with
        | first => rfl
        | next _ ha ih => subst ih; simp [Model.Agreed, strictAt, Model.Enough, Log.Party, Log.Started, honest] at ha
      subst this
      simp only [Model.Fit, Finset.filter_singleton, honest, not_true, if_false]
      exact ⟨Nat.one_pos, le_rfl⟩
    · cases hl with
      | first =>
        refine fun (h : Model.Enough ..) => ?_
        rw [Model.Enough, Finset.filter_singleton, if_neg] at h
        · exact Nat.not_succ_le_zero 0 h
        · rintro (⟨r, -, _, i, -, run, ⟨_, _, h⟩, -⟩ | h)
          exacts [List.not_mem_nil h, h honest]
      | next _ _ _ hp => simp [Log.Party, Log.Started] at hp
  have h := Silent.onDemand salty 1 _ _ encode false (saltModel encode) ∅ (asking encode false)
    (fun _ _ _ _ => ⟨fun _ => rfl, fun _ => .rfl, fun _ _ _ _ => Subsingleton.elim (α := Unit) _ _⟩)
    fun _ _ _ _ sub h => sub h
  have one : (saltModel encode).adv (.random uniform) ∅ goal (asking encode false) = 1 := by simp [run, ind]
  exact ⟨one, by simp [run, ind], one.ge.trans (h.1.trans_eq (by rw [h.2.1 he, add_zero]))⟩
end Aggregate.Witness
