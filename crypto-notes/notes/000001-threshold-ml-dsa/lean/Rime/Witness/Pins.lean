import Common.Ladder.Proof.Law
import Rime.Statement
/-! # Rime's game gives the adversary what it says

A bound on a game survives each change that takes a move from the adversary, hides a reply or makes a count harder to keep. The witnesses
of `Witness/Statement` follow one list of moves, with one run and one process at a party and one session. The claims here hold in each
state: whom the game serves and what it shows, what the counts of the win count, and what the premises on the adversary and the caps admit. -/
noncomputable section
namespace Rime.Model.Pins
open Classical Finset Function Common

/-- **Each move to an honest party is served, whatever came before.** A start, a delivery, Recover, an acknowledgement and a session request
get the reply of the party's step, and a description with a name of up to 255 bytes is taken. -/
def Serves : Prop := ∀ (ρ : Row) (W : World ρ.n) (x : Tests) (s : State ρ W),
  (∀ p, s.description = none → p.name.length ≤ 255 → Injective p.keys → (∀ j ∉ W.C, s.vk j = some (p.keys j)) →
    answer x (.name p) s = pure ((), { s with description := p })) ∧
  (∀ p ∈ s.description, (∀ j ∉ W.C,
      (·.1) <$> answer x (.start j) s = Option.map (·.1) <$> (round1 p (s.seed j) j).run ∧
      ∀ r, (fun y => (y.1, y.2.processes)) <$> answer x (.recover j r) s =
        (fun o => (o.isSome, s.processes ++ o.toList)) <$> (recover p (s.seed j) j r).run) ∧
    ∀ m r j a, s.runs[m]? = some (j, some a) → (·.1) <$> answer x (.deliver m r) s = Option.map (·.1) <$> (round x p (s.seed j) j a r).run) ∧
  (∀ j ∉ W.C, ∀ gid, (·.1) <$> answer x (.ack j gid) s = sample (unif Key) >>= fun rnd => (identitySign (s.seed j) "ack" gid rnd).run) ∧
  ∀ m y g a, s.processes[m]? = some (g, a) →
    (·.1) <$> answer x (.request m y) s = (·.1) <$> (session g a.toShare y (s.kept m)).via (a.answer (T := signer ρ W))
/-- **The adversary is shown the identity keys that the game holds.** -/
def ShowsKeys : Prop := ∀ (ρ : Row) (W : World ρ.n), Leaves (fun y => y.1 = y.2.vk) (setup (ρ := ρ) (W := W))
/-- **The handle that a Commit returns is on offer**, so sessions can follow each other with no Offer between them. -/
def NextHandle : Prop := ∀ (ρ : Row) (W : World ρ.n) g a hd salt (s : Store ρ W),
  Leaves (fun y => ∀ z ∈ y.1, y.2.1.offered z.2.2) (session g a (.commit hd salt) s)
/-- **The counts of the win count what they name.** Runs count in all and at one honest party, which is any one if `least` holds. Offers count
in all. Commitments and identifiers of bound sessions count under each group alone. -/
def CountsName : Prop := ∀ (ρ : Row) (W : World ρ.n) (k : Counts) (least : Prop) (s : State ρ W) (j : Fin ρ.n), j ∉ W.C → least ∨ j = W.h →
  s.runs.length ≤ k.qRun → (s.runs.map (·.1)).count j ≤ k.qG → s.log.countP (·.2.2 matches .offer) ≤ k.qOff →
  (∀ gid, s.log.countP (fun e => e.1 = gid ∧ e.2.2 matches .commit) ≤ k.qC ∧
    ∃ ids : Finset Dig, #ids ≤ k.qS ∧ ∀ i S con msg, (gid, i, .bind S con msg) ∈ s.log → con ∈ ids) → Within k least s
/-- **The premises on the adversary count oracle calls and moves apart.** -/
def CallsName : Prop := ∀ (ρ : Row) (W : World ρ.n) (w : Encoding.Wire (setting ρ W)) (A : Rime.Adversary w) (q : ℕ),
  ((∀ keys, Law.Calls (· matches .inl _) (A keys) q) → Rime.Calls A q) ∧ ((∀ keys, Law.Calls (· matches .inr _) (A keys) q) → Rime.Moves A q)
/-- **The caps admit their numbers, and each listed row is allowed.** -/
def CapsHold : Prop := (∀ (ρ : Row) (W : World ρ.n), W.qS ≤ 2 ^ 64 → W.qC ≤ 2 ^ 68 → W.qOff ≤ 2 ^ 94 → W.qRun ≤ 2 ^ 64 → Capped W) ∧
  ∀ ρ ∈ rows, ρ ∈ allowed

theorem serves : Serves := fun ρ W x s => by
  refine ⟨fun p h₁ h₂ h₃ h₄ => ?_, fun p hp => ⟨fun j hj => ⟨?_, fun r => ?_⟩, fun m r j a h => ?_⟩, fun j hj gid => ?_, fun m y g a h => ?_⟩
  · rw [answer, if_pos ⟨h₁, by omega, h₃, h₄⟩]
  · simp only [answer, Option.mem_def.1 hp, if_pos hj, bind_pure_comp, Functor.map_map]
  · simp only [answer, Option.mem_def.1 hp, if_pos hj, bind_pure_comp, Functor.map_map]
  · simp only [answer, Option.mem_def.1 hp, h, bind_pure_comp, Functor.map_map]
  · simp only [answer, if_pos hj, _root_.map_bind, Functor.map_map, id_map']
  · simp only [answer, h, Functor.map_map]
theorem afterAny {Q α β : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem showsKeys : ShowsKeys := fun _ _ => afterAny _ fun _ => afterAny _ fun _ => rfl
theorem nextHandle : NextHandle := fun ρ W g a hd salt s => by
  rw [session]
  split_ifs
  · refine afterAny _ fun v => ?_
    split_ifs
    · exact afterAny _ fun hd' z hz => by cases hz; exact update_self ..
    · exact fun _ => nofun
  · exact fun _ => nofun
theorem countsName : CountsName := fun ρ W k least s j hj hl h₁ h₂ h₃ h₄ => by
  refine ⟨h₁, ⟨j, hj, hl, le_of_eq_of_le ?_ h₂⟩, h₃, fun gid => ⟨le_of_eq_of_le ?_ (h₄ gid).1, ?_⟩⟩
  · rw [List.count, List.countP_map]; exact List.countP_congr fun _ _ => by simp
  · rw [under, List.countP_map, List.countP_filter]; exact List.countP_congr fun e _ => by
      obtain ⟨_, _, n⟩ := e
      cases n <;> simp
  · obtain ⟨ids, h, k⟩ := (h₄ gid).2
    refine (card_le_card fun con hc => ?_).trans h
    simp only [sessionIds, under, List.mem_toFinset, List.mem_filterMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
    obtain ⟨_, ⟨⟨_, i, n⟩, ⟨m, rfl⟩, rfl⟩, e⟩ := hc
    cases n <;> cases e
    exact k _ _ _ _ m
theorem callsName : CallsName := fun ρ W w A q => by
  refine ⟨fun h keys => ?_, fun h keys => ?_⟩ <;> convert h keys using 2 <;> rename_i x <;> cases x <;> rfl
theorem capsHold : CapsHold := ⟨fun _ _ a b c d => ⟨a, b, c, d⟩, fun ρ h => List.mem_flatMap.2 ⟨ρ, h, Row.self_fewer h⟩⟩
end Rime.Model.Pins
