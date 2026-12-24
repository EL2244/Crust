import LargeTables.Proof.Join.Runs.Swap
import LargeTables.Proof.Signer.Counts

/-! # The calls of the first translator -/
noncomputable section
namespace LargeTables.Run.Bridging
open Common Common.KeyOnly Common.Prog Finset Function Classical LargeTables.Setting Frame
open MoulinCores (Costs costs_iff)
open MoulinTables.Run.Local (leaves_bind leaves_map leaves_map' leaves_seq leaves_ite)

section Engine
variable {G : Setting} (C C' : Finset G.H) (X : G.Profile)
/-- The run has taken no more public replies than its rounds allow. -/
def Fine (L : G.Live) : Prop := L.prog.height ≤ G.top ∧
  (L.seen.length ≤ L.taken - L.prog.depth ∧ (L.levels < L.taken → L.seen.length + L.prog.depth + 1 ≤ L.taken) ∧
    (L.levels + 3 < L.taken → L.seen.length + L.prog.depth + 2 ≤ L.taken))
theorem take_calls (L : G.Live) (t j e) : (L.take t j e).Calls (fun _ => true) 1 := by
  cases e <;> simp only [Live.take, Live.chain]
  case slices => exact Calls.ite (Calls.ite (Calls.sample_bind fun _ => trivial) trivial) trivial
  case last => trivial
  all_goals exact Calls.ite (by first | exact (Calls.call_one _).map.map | exact (Calls.call_one _).map) trivial
theorem take_leaves {L : G.Live} (h : Fine L) (t j e) : Leaves (fun o => ∀ L' ∈ o, Fine L' ∧ L'.prog = L.prog) (L.take t j e) := by
  obtain ⟨a, b⟩ := h
  have chain (e) (k : L.prog.depth ≤ L.taken ∧ L.taken < L.levels ∨ L.taken = L.levels + 1 ∨ L.taken = L.levels + 2) :
      Leaves (fun L' => Fine L' ∧ L'.prog = L.prog) (L.chain e) := leaves_map _ fun r => ⟨⟨a, by
    simp only [List.length_append, List.length_singleton, Live.levels] at b k ⊢
    omega⟩, rfl⟩
  have some' {x : G.Code G.Live} (h : Leaves (fun L' => Fine L' ∧ L'.prog = L.prog) x) : Leaves (fun o => ∀ L' ∈ o, Fine L' ∧ L'.prog = L.prog) (some <$> x) :=
    leaves_map' h fun _ h _ e => by cases e; exact h
  cases e <;> simp only [Live.take]
  case slices sum y =>
    split
    · rename_i k
      have f (n) : ∀ L' ∈ some ({ L with
          taken := L.taken + 1, note := n, slices := fun ρ x => if L.prog.slice x = L.taken + 1 then y ρ x else L.slices ρ x } : G.Live),
          Fine L' ∧ L'.prog = L.prog := by
        rintro _ ⟨⟩
        refine ⟨⟨a, ?_⟩, rfl⟩
        have := k.1
        simp only [Live.levels] at b ⊢
        omega
      exact leaves_ite (fun n => f n) (f 0)
    · nofun
  case notes => split; exacts [some' (chain _ (.inl (by simp only [Live.levels]; omega))), nofun]
  case level =>
    split
    · exact leaves_map' (chain _ (.inl (by omega))) fun _ h _ e => by split at e <;> cases e; exact h
    · nofun
  case echo =>
    split
    · rename_i k
      refine leaves_map _ ?_
      rintro c _ ⟨⟩
      refine ⟨⟨a, ?_⟩, rfl⟩
      have := k.1
      simp only [Live.levels] at b this ⊢
      omega
    · nofun
  case form => split; exacts [some' (chain _ (.inr (.inl (by omega)))), nofun]
  case blind => split; exacts [some' (chain _ (.inr (.inr ‹_›))), nofun]
  case last =>
    intro L' e
    split at e
    · rename_i k
      cases e
      refine ⟨⟨a, ?_⟩, rfl⟩
      have := k.1
      simp only [Live.levels] at b this ⊢
      omega
    · cases e
/-- All live runs are fine. -/
def AllFine (s : G.Parties) : Prop := ∀ i n L, s.runs i n = .live L → Fine L
theorem put_cases {β : Type} {s : G.H → ℕ → β} {i n b j l} : Setting.put s i n b j l = b ∨ Setting.put s i n b j l = s j l := by
  unfold Setting.put
  by_cases a : j = i
  · subst a; rw [update_self]
    by_cases c : l = n
    · subst c; exact .inl (update_self ..)
    · exact .inr (update_of_ne c ..)
  · exact .inr (by rw [update_of_ne a])
theorem reply_count (s : G.Parties) (i n e) : (s.reply C C' i n e).Calls (fun _ => true) 1 := by
  unfold Parties.reply; split
  exacts [(take_calls ..).map.map, trivial]
theorem reply_leaves {s : G.Parties} (h : AllFine s) (i n e) : Leaves (fun o => AllFine o.2 ∧
    ∀ L L', s.runs i n = .live L → o.2.runs i n = .passed L' → L'.seen.length ≤ G.top + 3) (s.reply C C' i n e) := by
  unfold Parties.reply; split
  · rename_i L hL
    rw [Live.step, Functor.map_map]
    refine leaves_map' (take_leaves (h _ _ _ hL) ..) fun o ho => ?_
    have at' (b : G.Run) : Setting.put s.runs i n b i n = b := by simp only [Setting.put, update_self]
    have old (b : G.Run) (hb : ∀ L', b = .live L' → Fine L') : AllFine { s with runs := Setting.put s.runs i n b } := fun j l L' e =>
      put_cases.elim (fun k => hb _ (k.symm.trans e)) fun k => h _ _ _ (k.symm.trans e)
    obtain _ | L' := o
    · exact ⟨old _ nofun, fun _ _ _ e => by cases (at' _).symm.trans e⟩
    · obtain ⟨⟨a, b⟩, c⟩ := ho L' rfl
      dsimp only
      split
      · rename_i k
        refine ⟨old _ nofun, fun _ _ _ e => ?_⟩
        rw [at'] at e; cases e
        simp only [Live.levels, c] at a b k
        omega
      · exact ⟨old _ fun _ e => by cases e; exact ⟨a, b⟩, fun _ _ _ e => by rw [at'] at e; cases e⟩
  · rename_i k
    exact ⟨h, fun L _ e => (k L e).elim⟩
end Engine

variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (X : F.Rules)
theorem costs_relay (top : ∀ x y, X.profile x = some y → y.prog.height ≤ F.top) {c' : Bytes ⊕ F.Turn F.setting.Adv → ℕ} {c : Bytes ⊕ F.Turn F.Mail → ℕ} {a b : ℕ}
    (hash : ∀ z, c' (.inl z) ≤ c (.inl z)) (key : c' (.inr .key) ≤ c (.inr .key)) (share : ∀ y r, c' (.inr (.share y r)) ≤ c (.inr (.share y r)))
    (draw : ∀ j, c' (.inr (.draw j)) ≤ c (.inr (.draw j))) (start : ∀ j x, c' (.inr (.start j x)) ≤ c (.inr (.start j x)))
    (collect : ∀ j n, c' (.inr (.collect j n)) ≤ c (.inr (.collect j n))) (take : ∀ j s y, c' (.inr (.take j s y)) ≤ c (.inr (.take j s y)))
    (weights : ∀ g, c' (.inr (.weights g)) ≤ c (.inr (.weights g))) (matrix : c' (.inr .matrix) ≤ c (.inr .matrix))
    (move : ∀ x, c' (.inr (.move x)) ≤ c (.inr (.move x))) (prime : ∀ z, c' (.inr (.engine (.hash z))) ≤ a ∧ a ≤ c (.inr (.engine (.hash z))))
    (free : c' (.inr (.engine .ready)) = 0 ∧ c' (.inr (.engine .points)) = 0 ∧ ∀ i n, c' (.inr (.engine (.chosen i n))) = 0)
    (pass : ∀ i n r s y, r.length ≤ F.top + 3 → c' (.inr (.engine (.pass i n r s y))) ≤ b) (reply : ∀ i n e, a + b ≤ c (.inr (.engine (.reply i n e))))
    {P : F.Forger} {n : ℕ} (h : Costs c P n) : Costs c' (toRuns C C' X P) n := by
  rw [toRuns_eq]
  refine fun t _ => Costs.map (Signer.Counting.serve_kept (I := fun s : F.setting.Sim => AllFine s.parties) ?_ h _ (fun _ _ _ => nofun))
  have same {z : Bytes ⊕ F.Turn F.setting.Adv} {m} (s : F.setting.Sim) (l : c' z ≤ m) (f : AllFine s.parties) :
      Costs c' ((·, s) <$> ask z) m ∧ Leaves (fun r => AllFine r.2.parties) ((·, s) <$> ask z) := ⟨(Costs.call l).map, leaves_map _ fun _ => f⟩
  rintro (z | _ | ⟨y, r⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, u, y⟩ | g | _ | x | z | k | ⟨i, n, e⟩) s f
  · exact same s (hash _) f
  · exact same s (key) f
  · exact same s (share ..) f
  · exact same s (draw _) f
  · rw [relay, front_start, via_bind, via_call]
    refine ⟨(Costs.call (start j x)).bind (b := 0) (fun r => ?_) le_rfl, leaves_seq _ fun r => leaves_via ?_ _⟩ <;> unfold after <;> split
    · exact ⟨(free.2.2 ..).le, fun _ => ⟨free.2.1.le.trans (Nat.zero_le _), fun _ => trivial⟩⟩
    · trivial
    · rename_i y _ hy
      exact fun _ _ i n L e => put_cases.elim (fun k => by cases k.symm.trans e; exact ⟨top _ _ hy, Nat.zero_le _, fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩) fun k => f _ _ _ (k.symm.trans e)
    · exact f
  · exact same s (collect ..) f
  · exact same s (take ..) f
  · exact same s (weights _) f
  · exact same s (matrix) f
  · exact same s (move _) f
  · exact same (z := .inr (.engine (.hash z))) s ((prime z).1.trans (prime z).2) f
  · exact ⟨Costs.map (Costs.call (free.1.trans_le (Nat.zero_le _))), leaves_map (ask (.inr (.engine .ready))) fun _ => f⟩
  · simp only [relay, Mail.call, front, via_bind, Setting.hashed, via_via, via_call]
    have l := leaves_via (reply_leaves C C' f i n e) fun z => ask (F := F) (.inr (.engine (.hash z)))
    refine ⟨Signer.Counting.bind_leaves (a := a) (b := b) ?_ l (fun o ho => ?_) (reply ..), leaves_bind l fun o ho => ?_⟩
    · exact Costs.via (c := fun _ => a) (fun z => Costs.call (prime z).1) (by simpa using (Costs.of_calls (reply_count C C' s.parties i n e)).times a)
    · split
      · rename_i L L' e₁ e₂
        exact ⟨pass _ _ _ _ _ (by simpa using ho.2 _ _ e₁ e₂), fun _ => trivial⟩
      · trivial
    · split
      exacts [fun _ => ho.1, ho.1]

end LargeTables.Run.Bridging
