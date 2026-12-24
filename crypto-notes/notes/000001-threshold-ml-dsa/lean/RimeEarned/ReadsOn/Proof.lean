import RimeEarned.ReadsOn.Statement
import RimeCapped.ReadsOn.Proof
noncomputable section
namespace RimeEarned.ReadsOn
open Common Classical RimeCapped _root_.ReadsOn
open RimeCapped.ReadsOn (calls_then then0 calls_lift calls_need each0 calls_aside calls_forged)
variable {G : Sharing} {D : Any.Draws G} {U : Type}

theorem calls_hash (y) : (Any.Code.hash D y).Calls Sum.isLeft 1 := .call_one _
theorem calls_ask (c) : (Any.Code.ask D c).Calls Sum.isLeft 0 := .call_zero rfl 0
theorem calls_keyed (c) : (Any.Code.keyed D c).Calls Sum.isLeft 0 := .call_zero rfl 0
theorem calls_tag (vw i l) : (Any.Code.tag D vw i l).Calls Sum.isLeft 0 := ⟨le_rfl, fun _ => calls_keyed _⟩
theorem ask0 (c) : (liftM (Any.Code.ask D c) : Any.Step D _).run.Calls Sum.isLeft 0 := calls_lift (calls_ask c)
theorem calls_take {β : Type} {n} (s : Any.State G) (h) {f : Any.Party G → Any.Session G → Any.Step D (β × Any.State G)}
    (k : ∀ i u, (f i u).run.Calls Sum.isLeft n) : (s.take D h f).Calls Sum.isLeft n := by
  unfold Any.State.take
  cases s.sessions[h]?
  exacts [trivial, .map (k ..)]
theorem calls_commit (i : Any.Party G) (A : Mat) (gid : Dig) : (Any.commit D i A gid).run.Calls Sum.isLeft 0 :=
  then0 (calls_lift (.sample _ _)) fun _ => then0 (ask0 _) fun _ => then0 (calls_lift (calls_keyed _)) fun _ =>
    then0 (calls_lift (.each (a := 0) fun _ => .map (calls_ask _))) fun _ => then0 (calls_need _ _) fun _ => then0 (ask0 _) fun _ =>
      then0 (ask0 _) fun _ => then0 (ask0 _) fun _ => then0 (calls_need _ _) fun _ => then0 (calls_need _ _) fun _ => trivial
theorem calls_refine (A gid s sds es) : (Any.refine D A gid s sds es).run.Calls Sum.isLeft 0 := by
  refine then0 (each0 fun _ => then0 (ask0 _) fun _ => then0 (calls_need _ _) fun _ => calls_need _ _) fun _ =>
    then0 (calls_lift (.each (a := 0) fun _ => ?_)) fun _ => then0 (ask0 _) fun _ => trivial
  refine then0 (calls_need _ _) fun _ => then0 (ask0 _) fun _ => ?_
  with_reducible refine then0 (calls_need _ _) fun _ => then0 (ask0 _) fun _ => then0 (calls_need _ _) fun _ => ?_
  trivial
theorem calls_reveal (i k s msg live) : (Any.reveal D i k s msg live).run.Calls Sum.isLeft 2 :=
  then0 (calls_need _ _) fun _ => calls_then (b := 0) (calls_lift (.digest calls_hash _ _)) fun _ => then0 (ask0 _) fun _ =>
    then0 (calls_lift (.each (a := 0) fun _ => .ite (calls_tag ..) trivial)) fun _ => trivial
theorem calls_sign (i A gid key s sds tags) : (Any.sign D i A gid key s sds tags).run.Calls Sum.isLeft (G.ρ.K * 2) := by
  refine then0 (each0 fun _ => then0 (ask0 _) fun _ => then0 (calls_need _ _) fun _ => calls_need _ _) fun _ =>
    then0 (then0 (each0 fun _ => ?_) fun _ => trivial) fun _ => calls_lift (.each fun _ =>
      then0 (calls_need _ _) fun _ => then0 (calls_need _ _) fun _ => calls_then (b := 0) (calls_lift (.challengeOf calls_hash _ _)) fun _ =>
        then0 (ask0 _) fun _ => then0 (calls_need _ _) fun _ => trivial)
  split
  exacts [then0 (calls_lift (calls_tag ..)) fun _ => calls_need _ _, trivial]
theorem calls_respond (i key s j r) : (Any.respond D i key s j r).Calls Sum.isLeft 0 :=
  .bind (b := 0) (calls_ask _) fun _ => .bind (b := 0) (.each (a := 0) fun _ => .ite (calls_keyed _) trivial) fun _ => trivial
theorem calls_answer (a key) (m : Any.Move G) (s) : (Any.answer D a key m s).Calls Sum.isLeft (if m.isOracle then 1 else 2 * G.ρ.K + 2) := by
  cases m with
  | hash | ask => exact .map (.call_one _)
  | deal | name => trivial
  | commit i =>
    simp only [Any.answer]
    cases s.gid.filter _
    exacts [trivial, .map ((calls_commit i a.2 _).mono (Nat.zero_le _))]
  | «open» =>
    rw [Any.answer]
    refine (calls_take (n := 0) _ _ fun i u => ?_).mono (Nat.zero_le _)
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => then0 (then0 (calls_need _ _) fun _ => then0 (ask0 _) fun _ => trivial) fun _ => trivial
  | refine =>
    rw [Any.answer]
    refine (calls_take (n := 0) _ _ fun i u => ?_).mono (Nat.zero_le _)
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => then0 (calls_refine ..) fun _ => trivial
  | reveal =>
    rw [Any.answer]
    refine (calls_take (n := 2) _ _ fun i u => ?_).mono (Nat.le_add_left ..)
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => calls_then (b := 0) (calls_reveal ..) fun _ => trivial
  | sign =>
    rw [Any.answer]
    refine (calls_take (n := G.ρ.K * 2) _ _ fun i u => ?_).mono (show _ ≤ 2 * G.ρ.K + 2 by omega)
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => calls_then (b := 0) (calls_sign ..) fun _ => trivial
  | respond =>
    rw [Any.answer]
    refine (calls_take (n := 0) _ _ fun i u => ?_).mono (Nat.zero_le _)
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => then0 (calls_need _ _) fun _ => then0 (calls_lift (calls_respond ..)) fun _ => trivial
  | expire => exact .map (calls_take _ _ fun _ _ => trivial)
theorem calls_step (late a key checks) (m : Any.Move G) (s) :
    (AnySet.step D late a key checks m s).Calls Sum.isLeft (if m.isOracle then 1 else 2 * G.ρ.K + 2) := by
  unfold AnySet.step
  split
  · refine (calls_take (n := 0) _ _ fun i u => ?_).mono (Nat.zero_le _)
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => then0 (calls_need _ _) fun _ => then0 (ask0 _) fun _ => trivial
  · exact calls_answer ..
theorem calls_gives (key h i v ready) (js : List (Fin G.ρ.K)) (s) :
    ((js.mapM (AnySet.give D key h i v ready)).run s).run.Calls Sum.isLeft 0 := by
  induction js generalizing s with
  | nil => trivial
  | cons j js ih =>
    rw [List.mapM_cons]
    exact then0 (then0 (calls_need _ _) fun _ => then0 (calls_lift (calls_respond ..)) fun _ => trivial) fun _ => then0 (ih _) fun _ => trivial
theorem calls_party (pr late a key checks) (m : AnySet.Request G U) (s) :
    (AnySet.party pr D late a key checks m s).Calls Sum.isLeft (if m.isOracle then 1 else 2 * G.ρ.K + 2) := by
  obtain ⟨s, p⟩ := s
  cases m with
  | base u m =>
    rw [AnySet.party]
    cases AnySet.turned D p u m
    exacts [.map (calls_step ..), trivial]
  | respond u h js =>
    rw [AnySet.party]
    refine .ite trivial (.ite trivial (.map ((calls_take (n := 0) _ _ fun i u => ?_).mono (Nat.zero_le _))))
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => calls_gives ..
  | copy => trivial
theorem step : Step := by
  intro G U pr D late cp w 𝒜 q n c
  refine ⟨rfl, within_pr (calls_aside _ fun a _ key _ checks _ => ?_) le_rfl⟩
  refine Law.calls_mono (calls_serve' (fun m s => (calls_party pr late a key checks m s).law) (c _).1 (c _).2 _ (t := 7) fun r => ?_) (by omega)
  dsimp only
  cases r.2.1.key
  · trivial
  · dsimp only [Option.elim]; exact (calls_forged calls_hash ..).map.law
theorem lead_of (h : AnySet.Unforgeable) : Lead := fun G κ ℓ fit pr cp e D near U w 𝒜 q n c =>
  have u := (step G U pr D false cp w 𝒜 q n c).2
  have v := h G κ ℓ fit pr cp e D near U w 𝒜 q n c
  ⟨u.mono (add_le_add v.1 le_rfl), fun s => u.mono (add_le_add (v.2 s) le_rfl)⟩
end RimeEarned.ReadsOn
