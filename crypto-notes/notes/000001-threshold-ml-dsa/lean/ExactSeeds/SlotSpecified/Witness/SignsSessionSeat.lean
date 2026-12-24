import ExactSeeds.SlotSpecified.Witness.SignsSessionHost
/-! # The asks of the session, behind the code that hands calls on -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing.Behind
open Classical Finset Function Common Suite
open _root_.ExactSeeds.Joined.Specified.Witness.Signing.Behind
open SlotRuns (Engine)
open SeedEngine.Setting (put)
open SeedEngine.Setting (Call Hash)
open SeedEngine.Specified (Lots layer intake watch shelve Trail)
open SeedEngine.Setting (desk)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {A : Mat} (β : G.H → (Z.Y A).Beside) (ω : Lots (Z.Y A))
  (g : (Z.low A).long.Streams) (told : Proof.Told Z A) (y : G.H → G.Wires)
/-- A call for one key, raised and handed on again. -/
def pass (c : (S.J A).Calls) (v : Seat Z A) : (S.J A).Caller ((S.J A).Answers c × Seat Z A) :=
  (raise β c).serve (fun x v => handOn ω g told y x v) v
variable (v : Seat Z A)
theorem pass_name (x) : pass β ω g told y (.inl (.inl (.name x))) v = (·, v) <$> call (R := (S.J A).Answers) (.inl (.inl (.name x))) := by
  simp only [pass, raise, SeedEngine.Specified.Hashing.expand, via_call, serve_call, handOn, layer, shelve, via_map, serve_map, relay,
    Functor.map_map]
theorem pass_chain (r d e) : pass β ω g told y (.inl (.inl (.chain r d e))) v =
    (fun h => ((h.1, 0, h.2.2), v)) <$> call (R := (S.J A).Answers) (.inl (.inl (.chain r d e))) := by
  simp only [pass, raise, SeedEngine.Specified.Hashing.expand, SeedEngine.Specified.Hashing.ask, via_call, serve_call, handOn, layer, shelve,
    via_map, serve_map, relay, Functor.map_map]
theorem pass_oracle (z) : pass β ω g told y (.inl (.inr z)) v = (·, v) <$> call (R := (S.J A).Answers) (.inl (.inr z)) := serve_call ..
theorem pass_fix (t u k) : ∃ f : (S.J A).Answer → Seat Z A, pass β ω g told y (.inr (.fix t u k)) v = (fun a => (a, f a)) <$>
    call (R := (S.J A).Answers) (.inr (.fix (fun P => SeedEngine.Setting.Answers.table fun u => (Z.low A).read P u
      (SeedEngine.Specified.given {(S.J A).E.plus} (Classical.arbitrary _) v.1.2.1.1 g (fun _ => .inr told) (.inl u)))
      (Use.table fun u => Z.read A u ((Z.low A).lengthened v.1.2.1.1 (Z.spot A u) (told _))) y)) ∧ ∀ a, (f a).1.1 = v.1.1 ∧ (f a).2 = v.2 := by
  refine ⟨fun a => if a = .refused then v else ((v.1.1, v.1.2.1, some (v.1.2.2.getD (fun _ => .inr told, v.1.2.1.1))), v.2), ?_,
    fun a => by dsimp only; split <;> exact ⟨rfl, rfl⟩⟩
  simp only [pass, raise, serve_call, handOn, layer, serve_map, relay, Functor.map_map]
/-- Desk and watch count the same salts, and no batch is listed. -/
def Level (v : Seat Z A) : Prop := v.1.1.1.count = v.1.1.2.count ∧ ∀ j, v.2 j = []
theorem pass_draw (i) : ∃ f : (S.J A).Answer → Seat Z A, pass β ω g told y (.inr (.draw i)) v = (fun a => (a, f a)) <$>
    call (R := (S.J A).Answers) (.inr (.draw i)) ∧ ∀ a, Level v → Level (f a) := by
  let j := (S.J A).holder i
  refine ⟨fun a => match a with
    | .salt _ => ((({ v.1.1.1 with count := update v.1.1.1.count j (v.1.1.1.count j + 1) },
        { v.1.1.2 with count := update v.1.1.2.count j (v.1.1.2.count j + 1) }), v.1.2), v.2)
    | _ => v, ?_, fun a h => ?_⟩
  · simp only [pass, raise, serve_call, handOn, layer, intake, desk, watch, serve_map, relay, Functor.map_map]
    erw [Equiv.symm_apply_apply]
    exact congrArg (· <$> _) (funext fun a => by cases a <;> simp [j])
  · cases a <;> first | exact h | exact ⟨by simp only [h.1], h.2⟩
/-- What the layer holds of other parties stays. -/
def Beside (i : G.H) (v v' : Seat Z A) : Prop := ∀ j ≠ i, v'.2 j = v.2 j ∧
  v'.1.1.1.runs ((S.J A).holder j) = v.1.1.1.runs ((S.J A).holder j) ∧ v'.1.1.2.runs ((S.J A).holder j) = v.1.1.2.runs ((S.J A).holder j)
theorem Beside.refl (i) : Beside i v v := fun _ _ => ⟨rfl, rfl, rfl⟩
theorem pass_start (i x) {z} (p : (S.J A).X.parse x = some z) : ∃ f : (S.J A).Answer → Seat Z A,
    pass β ω g told y (.inr (.start i x)) v = (fun a => (a, f a)) <$> call (R := (S.J A).Answers) (.inr (.start i x)) ∧
    (∀ a, Beside i v (f a) ∧ (f a).1.1.1.count = v.1.1.1.count ∧ (f a).1.1.2.count = v.1.1.2.count) ∧ ∀ rid m, let n := v.1.1.1.count ((S.J A).holder i)
      (f (.named rid m)).2 i = v.2 i ++ [n] ∧ (f (.named rid m)).1.1.1.runs ((S.J A).holder i) n = some (z.prog, 0, 0) ∧
      (f (.named rid m)).1.1.2.runs ((S.J A).holder i) (v.1.1.2.count ((S.J A).holder i)) = some ⟨⟨z.prog, rid, rid⟩, 0, false, ∅⟩ := by
  let j := (S.J A).holder i
  refine ⟨fun a => match a with
    | .refused => v
    | .named rid _ => ((({ v.1.1.1 with runs := put v.1.1.1.runs j (v.1.1.1.count j) (some (z.prog, 0, 0)) },
        { v.1.1.2 with runs := put v.1.1.2.runs j (v.1.1.2.count j) (some ⟨⟨z.prog, rid, rid⟩, 0, false, ∅⟩) }), v.1.2),
        update v.2 i (v.2 i ++ [v.1.1.1.count j]))
    | _ => (v.1, update v.2 i (v.2 i ++ [v.1.1.1.count j])), ?_, fun a => ?_, fun rid m => ⟨update_self .., put_here .., put_here ..⟩⟩
  · simp only [pass, raise, serve_call, handOn, layer, intake, desk, watch, serve_map, relay, Functor.map_map]
    erw [Equiv.symm_apply_apply]
    exact congrArg (· <$> _) (funext fun a => by cases a <;> simp [j, p])
  · have ne {l} (h : l ≠ i) : (S.J A).holder l ≠ j := (S.J A).holder.injective.ne h
    cases a <;> first | exact ⟨Beside.refl v i, rfl, rfl⟩ | exact ⟨fun l h => ⟨update_of_ne h .., rfl, rfl⟩, rfl, rfl⟩ | skip
    exact ⟨fun l h => ⟨update_of_ne h .., put_away _ _ _ (ne h), put_away _ _ _ (ne h)⟩, rfl, rfl⟩
/-- What a party sends, by the answer to the ask. -/
theorem sent_eq (a : (S.J A).Answer) : (match a with | .batch m => m | _ => .stop : (S.J A).E.Sent) = a.engine := by cases a <;> rfl
theorem beside_step (i n) (a : (S.J A).Answer) (b f) (k) :
    Beside i v (if a = .refused then v else (((v.1.1.1.sent ((S.J A).holder i) n b, v.1.1.2.move ((S.J A).holder i) n k f), v.1.2), v.2)) := by
  split
  · exact Beside.refl v i
  · intro j h
    have ne : (S.J A).holder j ≠ (S.J A).holder i := (S.J A).holder.injective.ne h
    refine ⟨rfl, ?_, put_away _ _ _ ne⟩
    cases b <;> first | rfl | exact put_away _ _ _ ne
theorem pass_join (i m) : pass β ω g told y (.inr (.join i 0 m)) v = (fun a => (a, if a = .refused then v else
    (((v.1.1.1.sent ((S.J A).holder i) ((v.2 i).getD 0 0) a.engine, v.1.1.2.move ((S.J A).holder i) ((v.2 i).getD 0 0) false
      fun t => if a.engine = .stop then none else some { t with live := true }), v.1.2), v.2))) <$>
    call (R := (S.J A).Answers) (.inr (.join i 0 m)) := by
  simp only [pass, raise, serve_call, handOn, layer, intake, desk, watch, serve_map, relay, Functor.map_map]
  erw [Equiv.symm_apply_apply]
  exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
theorem pass_verdict (i m) : ∃ f : (S.J A).Answer → Seat Z A,
    pass β ω g told y (.inr (.verdict i 0 m)) v = (fun a => (a, f a)) <$> call (R := (S.J A).Answers) (.inr (.verdict i 0 m)) := by
  simp only [pass, raise, serve_call, handOn, layer, intake, desk, watch, serve_map, relay, Functor.map_map]
  erw [Equiv.symm_apply_apply]
  exact ⟨_, rfl⟩
/-- The state of the layer after a reply. -/
def after (i : G.H) (a : (S.J A).Answer) (f : Trail (S.J A).E → Option (Trail (S.J A).E)) : Seat Z A := if a = .refused then v else
  (((v.1.1.1.sent ((S.J A).holder i) ((v.2 i).getD 0 0) a.engine, v.1.1.2.move ((S.J A).holder i) ((v.2 i).getD 0 0) true f), v.1.2), v.2)
theorem pass_round (i e) : ∃ (e' : (S.J A).E.Str) (post : (S.J A).Answer → (S.J A).Caller ((S.J A).Answer × Seat Z A)),
    pass β ω g told y (.inr (.round i 0 e)) v = call (R := (S.J A).Answers) (.inr (.round i 0 e')) >>= post ∧
    (∀ u, v.1.1.1.runs ((S.J A).holder i) ((v.2 i).getD 0 0) = some u → e' = Z.fill A u.1 ((S.J A).holder i) u.2.1 u.2.2 e) ∧
    (∀ a, a.engine = .stop → ∃ v', post a = pure (a, v') ∧ Beside i v v') ∧
    ∀ a t, a.engine ≠ .stop → v.1.1.2.runs ((S.J A).holder i) ((v.2 i).getD 0 0) = some t → t.live →
      post a = (fun h => (a, after v i a fun t => some { t with stage.now := h.1, len := t.len + 1 })) <$>
        call (R := (S.J A).Answers) (.inl (.inl (.chain (t.len + 1) t.stage.now e'))) := by
  let j := (S.J A).holder i
  let n := (v.2 i).getD 0 0
  let e' := ((v.1.1.1.runs j n).map fun u => Z.fill A u.1 j u.2.1 u.2.2 e).getD e
  let stay (a : (S.J A).Answer) : Seat Z A := if a = .refused then v else (((v.1.1.1.sent j n a.engine, v.1.1.2), v.1.2), v.2)
  refine ⟨e', fun a => match v.1.1.2.runs j n with
    | some t => if t.live ∧ a.engine ≠ .stop then (fun h => (a, after v i a fun t => some { t with stage.now := h.1, len := t.len + 1 })) <$>
        call (R := (S.J A).Answers) (.inl (.inl (.chain (t.len + 1) t.stage.now e'))) else pure (a, after v i a fun _ => none)
    | none => pure (a, stay a), ?_, fun u h => by simp only [e', j, n, h]; rfl, fun a h => ?_, fun a t h k l => ?_⟩
  · have a := layer_round (X := (S.J A).X) (I := filling (Z.fill A)) (C := {(S.J A).E.plus}) (F := Classical.arbitrary _) (d := ω.1) (g := g)
      v.1 (fun _ _ _ _ => rfl) j n e (show Unit from ())
    simp only [pass, raise, serve_call, handOn]
    refine (congrArg (fun p => _ <$> Prog.serve _ p _) a).trans ?_
    have q (st p) : relay y st 0 (.reply j n e' p) .refused =
        (fun b => (b.engine, b)) <$> call (R := (S.J A).Answers) (.inr (.round i 0 e')) := by
      simp only [relay]
      erw [Equiv.symm_apply_apply]
      exact congrArg (· <$> _) (funext fun b => by cases b <;> rfl)
    rw [serve_seq, serve_call, _root_.map_bind]
    erw [q, bind_map_left]
    refine congrArg (call (R := (S.J A).Answers) (.inr (.round i 0 e')) >>= ·) (funext fun b => ?_)
    cases v.1.1.2.runs j n with
    | none => rfl
    | some t =>
      dsimp only
      by_cases c : t.live ∧ b.engine ≠ .stop
      · rw [if_pos c, if_pos c]
        simp only [serve_map, serve_call, relay, Functor.map_map]
        rfl
      · rw [if_neg c, if_neg c]
        rfl
  · dsimp only
    split
    · rw [if_neg (by simp [h])]
      exact ⟨_, rfl, beside_step v i _ _ _ _ _⟩
    · refine ⟨_, rfl, ?_⟩
      simp only [stay, h]
      split <;> exact Beside.refl v i
  · dsimp only
    rw [show v.1.1.2.runs j n = _ from k]
    exact if_pos ⟨l, h⟩
theorem pass_other {x : (S.J A).Ask} (h : ¬ Specified.Proof.Seat.Drives x) :
    pass β ω g told y (.inr x) v = (·, v) <$> call (R := (S.J A).Answers) (.inr x) := by
  cases x <;> first | exact absurd trivial h | exact serve_call ..
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing.Behind
