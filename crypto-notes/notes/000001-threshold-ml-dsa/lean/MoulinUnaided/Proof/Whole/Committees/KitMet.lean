import MoulinUnaided.Proof.Whole.Channels.LateTopWit
import MoulinUnaided.Proof.Whole.Committees.KitBase
import MoulinUnaided.Proof.Whole.Committees.KitSpec
import MoulinUnaided.Proof.Whole.Committees.Setup
open Common Moulin.Proof MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Piece)
open MoulinUnaided.Whole.DigestLayer (Named Context Codes)

deriving instance Countable for DigestLayer.Named

theorem rosters_of (r : ℕ → Bytes) (c : Context ℕ) :
    ∀ b ∈ Context.rosters (Sum.map r (bytesBy r) c), ∃ n, b = r n := by
  rcases c with n | t
  · simp [Context.rosters]
  · rcases h : t.new with _ | ⟨ρ, y⟩ <;>
      simp [Context.rosters, bytesBy, h]

theorem met : Met := by
  intro c nb cnt cap width K f pk hash
  have fin := readable_finite width
  let count := fin.toFinset.sup Encodable.encode + 1
  obtain ⟨G, number, ok, hc, hH⟩ := exists_setup count c
  have hi : ∀ b, (readCommittee width b).isSome → Encodable.encode b < count := fun b h =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Encodable.encode) (fin.mem_toFinset.2 h))
  have hinj : Set.InjOn (Encodable.encode : Bytes → ℕ) {b | (readCommittee width b).isSome} :=
    Encodable.encode_injective.injOn
  have shaped := hH.1 0 (by omega) ⟨3, 3, .c32, ∅⟩ (by unfold Fit; decide)
  have hne : (Finset.Icc 1 3 : Finset ℕ).Nonempty := ⟨1, by simp⟩
  obtain ⟨j, -⟩ : (G.on (number 0 ⟨3, 3, .c32, ∅⟩)).Nonempty :=
    Finset.image_nonempty.1 (show ((G.on (number 0 ⟨3, 3, .c32, ∅⟩)).image G.point).Nonempty from shaped.2.2.1 ▸ hne)
  have := Late.inputs j
  obtain ⟨a, ha⟩ := Late.coded Hashed
  obtain ⟨bF, hb⟩ := Late.coded (DigestLayer.Part (eng G) (Item G))
  obtain ⟨cI, hcI⟩ := Late.coded
    (Pairwise.Input (eng G) (hashed Long (Vec 5 Fq) Long))
  let N : Hosts (eng G) := ⟨cnt, cap⟩
  let r (p : Public N) := rosterOf width p Encodable.encode number
  choose out hout using fun p : Public N =>
    exists_onto (Outside (Party G) (r p)) (outside_infinite j (rosterOf_ne_one (w := width) (p := p)))
  let A (p : Public N) : Codes (eng G) (Item G) Long (Vec 5 Fq) Long :=
    ⟨hash, a, fun _ => bF, fun _ _ => bF, fun _ => cI, r p, out p⟩
  have hn := hH.2
  refine ⟨G, ⟨nb, N, K, A, f, pk, width, count, Encodable.encode, number⟩, ok, hc,
    ⟨fun _ _ => rfl, fun p => ⟨⟨ha, fun _ => hb, fun _ _ _ _ _ h => ⟨congrArg _ (hcI h), fun _ => hcI h⟩,
      rosterOf_injective, (hout p).1⟩, ?_, ?_⟩,
      hH, hi, hinj⟩, ?_, fun _ _ _ => hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  ·
    intro b ρ hρ hfit
    have hs : fitOf width p b = some ρ := fitOf_some.2 ⟨hρ, hfit⟩
    have := rosterOf_num hn hi hinj (p := p) (show (fitOf width p b).isSome by simp [hs])
    simpa [numOf, hs] using this
  ·
    intro y c' e
    have hy : out p y ∈ Outside (Party G) (r p) := (hout p).2 ▸ Set.mem_range_self y
    exact hy ⟨c', e.symm⟩
  ·
    intro p i i' cx ct ct' ⟨b, hb', ρ, hρ, hfit⟩
    have : (i, i', cx, ct, ct') ∈ Set.range (out p) := by
      rw [(hout p).2]
      rintro ⟨c', e⟩
      obtain ⟨n, rfl⟩ := rosters_of (r p) c' b (e ▸ hb')
      rcases rosterOf_cases (w := width) (p := p) (index := Encodable.encode) (number := number) n with h | h
      · obtain ⟨ρ', hρ'⟩ := Option.isSome_iff_exists.1 h
        obtain ⟨h1, h2⟩ := fitOf_some.1 hρ'
        rw [h1] at hρ
        cases hρ
        exact hfit h2
      · have h' : readCommittee width (r p n) = none := h
        rw [h'] at hρ
        cases hρ
    exact this
theorem parts : Parts := fun _ _ _ _ _ _ h waves p => ⟨fun _ _ _ _ _ _ _ e => h p _ _ e, waves⟩
end MoulinUnaided.Whole.Committees.Wit
