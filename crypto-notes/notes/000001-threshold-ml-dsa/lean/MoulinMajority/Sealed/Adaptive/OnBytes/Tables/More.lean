import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Games
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.More
/-! # Levels, few forks and the answers to calls, in the game on bytes -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions (types Given)
variable {G : Setup} {V α : Type} {N : Setting G V}

theorem Tidy.leaves {Q : Type} {R : Q → Type} {ok : Q → Prop} {P : α → Prop} {p : Prog Q R α} (h : Tidy ok P p) : Leaves P p := by
  induction h with
  | ret u => exact u
  | ask _ _ ih => exact ih
theorem tested_bytes (x) {c : Config (onBytes N)} (h : Tested (asRead c)) : Leaves (fun y => Tested (asRead y.2)) ((modelOnBytes N).answer x c) := by
  rw [answer_left]
  refine leaves_via ?_ _
  cases x with
  | oracle z => exact fun _ => h
  | ideal _ x => exact x.elim
  | corrupt i =>
    show Tested (asRead (Prod.snd (ite ..)))
    split_ifs
    exacts [h, ⟨h.1, fun _ _ _ _ _ m => (List.mem_cons.1 m).elim nofun (h.2 _ _ _ _ _)⟩]
  | step i run x =>
    rw [answering]; split_ifs
    swap; · exact h
    refine fun _ => Rule.leaves_bind (Rule.leaves_true _) fun o _ => Rule.leaves_bind (leaves_via (leaves_via
      (tidy_desk N.form (i := i) (l := (c.state i).1.1) (h.1 i) o fun _ _ _ _ _ v => v.2.1.1).leaves _) _) fun y u =>
      ⟨fun j => ?_, fun j r z w l m => (List.mem_cons.1 m).elim (fun e => ?_) (h.2 _ _ _ _ _)⟩
    · by_cases e : j = i
      · subst e; simp only [asRead, stepped, update_self]; exact u.1
      · exact (congrArg (fun s : (onBytes N).State => s.2.All _) (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ c.state)).mpr (h.1 j)
    · injection e with _ _ _ e e'; exact ⟨e', fun z m => (u.2 z (e ▸ m)).elim fun _ v => v⟩
theorem reach_tested {P P' : Log (layered N.form) → Prop} {win win' : Goal (layered N.form) α}
    (h : ∀ g a c, Tested c → fixed g ((fun b => decide b) <$> ((win a c).via N.oracle >>= fun b => pure (b ∧ P c.log))) true ≤
      fixed g ((fun b => decide b) <$> ((win' a c).via N.oracle >>= fun b => pure (b ∧ P' c.log))) true) (A) : reachIf N P win A ≤ reachIf N P' win' A := by
  have : ∀ z, Countable (Octet.Ans G z) := fun z => by
    rcases z with z | z
    exacts [countable_turned (G := G) (.inr (.inl z)), countable_turned (G := G) (.inl z)]
  have form (P) (win : Goal (layered N.form) α) : reachIf N P win A = (Game.on (Octet.law G) (begun (onBytes N) id <$> (onBytes N).setup) (modelOnBytes N).answer
      fun a c => (fun b => decide b) <$> ((win a (asRead c)).via N.oracle >>= fun b => pure (b ∧ P (asRead c).log))).chance A := by
    rw [reach_play, chance_on, ← lazy_decide]
    simp only [Hop.play, _root_.map_bind]
  rw [form, form]
  refine on_le _ (fun _ c c' => c = c' ∧ Tested (asRead c)) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, leaves_at (tested_bytes x s) y m⟩) (fun g f c c' ⟨u, s⟩ => u ▸ h g f _ s) A
  refine leaves_at (P := fun y : Start N.form × Config (onBytes N) => Tested (asRead y.2)) (Rule.leaves_bind (leaves_via
    (P := fun r => ∀ i, (r.2.1 i).2.procs = fun _ => none) ?_ _) fun r u => ?_) y m
  · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ _ => rfl
  · exact And.intro (fun i p a v => by cases (congrFun (u i) p).symm.trans v) fun _ _ _ _ _ v => by simp [asRead, begun] at v
theorem bytesBorne : BytesBorne := fun _ _ _ _ _ few =>
  ⟨reach_tested fun g _ _ s => then_le g _ fun _ v => ⟨v.1, v.2.budget few s.2⟩, reach_tested fun g _ _ s => then_le g _ fun _ v => ⟨v.1, v.2.budget few s.2⟩⟩
theorem bytesLevels : BytesLevels := fun G V N level => reach_tested fun g f c s => by
  have hT : ∀ c B, (model N.form).tolerates c B → #B < c.T := fun _ _ h => h.1
  simp only [Model.unapproved, Model.forged, Model.valid, forges, Hop.via_bind, Hop.via_pure, LawfulMonad.bind_assoc, pure_bind]
  simp only [← LawfulMonad.bind_assoc]
  refine then_le g _ fun _ ⟨⟨⟨⟨v, hp⟩, new⟩, st⟩, b⟩ => ?_
  have given : Given N.form.level c.log.pub f.origin := hp.1.resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, m, u⟩ => by
    rw [(s.2 _ _ _ _ _ m).1] at u; cases u
  exact ⟨⟨v, given, fun x => Model.New.up _ _ hT (Fin.le_last level) (fun _ _ => .inl rfl) hp new _ .first (x.trivial given), st⟩, b⟩
theorem bytesOraclesPassed : BytesOraclesPassed := fun _ _ _ _ _ => rfl
end MoulinMajority.Adaptive.Sealed.OnBytes
