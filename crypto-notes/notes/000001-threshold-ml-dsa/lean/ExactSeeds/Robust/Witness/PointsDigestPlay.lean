import ExactSeeds.Robust.Witness.PointsDigestTop
import ExactSeeds.Robust.Witness.PointsPlayBatch
import ExactSeeds.Robust.Witness.PointsBareMet
/-! # Words that read no digest, in the game among four holders

Holder 0 is corrupt. A short program makes one batch, has the holders 1 and 2 approve two different messages, and starts the one attempt at
each of them on its own message. If words read no digest, the two messages of Top and the point of holder 0 decode to `w₁`, while no request
has a quorum and no message is signed. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open Play (four)
variable {G : Engine four} {ρ : Rule}

theorem readAll_congr {Γ : Profile} {G : Engine Γ} {t₀ : Vec 6 Fq} {u : G.Sight} {a : Fin G.most} {y y' : G.H → G.Packet}
    (h : ∀ j ∈ u.O, y j = y' j) (k i) : readAll t₀ u a y k i = readAll t₀ u a y' k i :=
  congrArg (G.coordE _) (RobustTools.Proof.Word.decode_congr _ (fun j hj => by rw [h j hj]) _)
namespace Choices
variable (x : Choices G ρ) (m' : Bytes) (W : World)
/-- The same choices with another message. -/
def other : Choices G ρ := { x with msg := m' }
/-- The program. It gives the decoded bits of Top if both honest holders have sent a message. -/
def split (a : Fin G.most) (pk : Online.Key) : G.Caller ρ W (Option (Fin (6 * 256) → Fin 4 → ZMod 2)) :=
  x.prepare W m' fun g => ask W (.start (1 : Fin 4) x.request x.lays) >>= fun o₁ =>
  ask W (.start (2 : Fin 4) (x.other m').request x.lays) >>= fun o₂ => hashes W (x.naming g) >>= fun g₀ =>
  pure (match o₁, o₂ with
    | .sent .., .sent .. => some (readAll pk.2 (x.view g g₀) a (x.packets pk g g₀ ![.refused, o₁, o₂, .refused]))
    | _, _ => none)
/-- The program calls `H'` once, starts two runs and makes one offer. -/
theorem split_counts (a pk) : Counts.Bound (G := G) ⟨1, 0, 0, 0, 2, 1, 0, 0, 0, 0⟩ (x.split m' W a pk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> iterate 14 refine calls_step rfl fun _ => ?_
  all_goals trivial

variable {m'} {cap : ℕ} (a : Rho × Mat) (s : Pair) (hc : G.corrupt = {0}) (ne : m' ≠ x.msg)
include hc ne
/-- The start of holder 2 on the other message leaves the attempt unsettled too. -/
theorem rules_other {st : St ρ} (h : x.Ready m' st) (hash) :
    let st' := put st (1 : Fin 4) (startAt (st.party (1 : Fin 4)) x.request)
    memory (G := G) (Q := W.Q ⊕ G.Hash) (R := Two W.R Hash.Ans) ρ cap hash a s (.start (2 : Fin 4) (x.other m').request) st' =
      pure (.done, put st' (2 : Fin 4) (startAt (st.party (2 : Fin 4)) (x.other m').request)) := by
  simp only [memory, Robust.host]
  rw [if_pos ⟨by simp [hc], Play.mayStart h.prep h.second (by decide) (by decide)⟩]
  refine if_neg (no_quorum (i := (1 : Fin 4)) rfl (hc ▸ (by decide : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) \ {0})) fun y hy e => ne ?_)
  have hy : y ∈ (st.party (1 : Fin 4)).runs ++ [⟨x.request, [], true⟩] := hy
  rw [h.first.2.1, List.nil_append, List.mem_singleton] at hy
  exact (congrArg Request.msg (hy ▸ e : x.request = _)).symm
/-- **Control: words that read no digest, in the game.** Among four holders with holder 0 corrupt, let the hidden and the known words be the same
under all digests. Then the program gets the bits of the high part `w₁` of the attempt from starts on two messages, whatever is drawn, while the
attempt has not settled and no message is signed. -/
theorem split_top (F : G.Fits) (l : 0 < G.most) (cp : 1 ≤ cap) (g₁ : G.Dg) (hk : ∀ r g, x.known.word r g = x.known.word r g₁) (hid : G.Streams) :
    Leaves (fun y => y.1 = some (fun k i => Shares.bitOf (tops (a.2.app (modq (y.2.2.1.values.nonce (0, 0)))) k) i) ∧
        y.2.2.1.settled (0, 0) = none ∧ y.2.2.1.signed = [])
      (ends ρ W cap a s (noDigest g₁ hid) (x.split m' W ⟨0, l⟩ (a, image a.2 s))) := by
  refine x.prepare_leaves W cap a s _ hc cp m' fun g st T h => ?_
  refine .step (x.host_start W cap a s _ l g (fun _ _ => []) (fun _ => []) T (x.rules_one W cap a s hc h)) ?_
  rintro ⟨_, T⟩ ⟨g₀, R, e, -, rfl⟩
  refine .step ((x.other m').host_start W cap a s _ l g _ _ T (x.rules_other W a s hc ne h)) ?_
  rintro ⟨_, T'⟩ ⟨g₀', R', -, grow, rfl⟩
  refine hashes_again W cap a s _ (grow _ _ e) ⟨congrArg some (funext₂ fun k i => ?_), h.settled, h.signed⟩
  have t : (noDigest g₁ hid).mix (x.passed g).streams = noDigest g₁ (hid.mix (x.passed g).streams) := by
    rw [← noDigest_mix]
    exact congrArg (fun w => Streams.mix _ { (x.passed g).streams with word := w }) (funext₂ hk)
  refine (readAll_congr (fun j hj => ?_) k i).trans (two_requests (A := a.2) (a := ⟨0, l⟩) F.engine (x.passed g) x.request m' x.lays g₀ g₀' g₁
    (by decide : 2 * 1 < #({0, 1, 2} : Finset (Fin 4))) Nat.one_pos ({0, 1} : Finset (Fin 4))
    (x.dealt a s g st.values) (hid.mix (x.passed g).streams) k i)
  rw [← t]
  rcases (by decide : ∀ j : Fin 4, j ∈ ({0, 1, 2} : Finset (Fin 4)) → j = 0 ∨ j = 1 ∨ j = 2) j hj with rfl | rfl | rfl
  · exact x.packets_eq a s _ F.corrupt hc fun z => absurd rfl z
  · exact x.packets_eq a s _ F.corrupt hc fun _ => rfl
  · rfl
end Choices
/-- **The premises of this control can be met.** Among four holders with holder 0 corrupt there is an engine at the sizes of the design that
fits. On it the program keeps to small counts and, with words that read no digest, gets the bits of `w₁` with no message signed, in every world,
for every key and for any two different messages. -/
theorem split_met : ∃ (G : Engine four) (a₀ : Fin G.most), G.Fits ∧ G.Sized ∧ G.corrupt = {0} ∧
    ∀ (ρ : Rule) (x : Choices G ρ) (m' : Bytes) (W : World) (a : Rho × Mat) (s : Pair) (g₁ : G.Dg) (hid : G.Streams), m' ≠ x.msg →
      let x' : Choices G ρ := { x with known := noDigest g₁ x.known }
      Counts.Bound ⟨1, 0, 0, 0, 2, 1, 0, 0, 0, 0⟩ (x'.split m' W a₀ (a, image a.2 s)) ∧
      Leaves (fun y => y.1 = some (fun k i => Shares.bitOf (tops (a.2.app (modq (y.2.2.1.values.nonce (0, 0)))) k) i) ∧ y.2.2.1.signed = [])
        (ends ρ W 1 a s (noDigest g₁ hid) (x'.split m' W a₀ (a, image a.2 s))) := by
  obtain ⟨G, fits, z, m, -, c, -⟩ := engine_of_four 1 (by decide)
  refine ⟨G, ⟨0, by omega⟩, fits, z, c, fun ρ x m' W a s g₁ hid ne => ⟨Choices.split_counts .., ?_⟩⟩
  exact bind_pure (ends ..) ▸ leaves_bind (Choices.split_top { x with known := noDigest g₁ x.known } W a s c ne fits _ le_rfl g₁
    (fun _ _ => rfl) hid) fun _ h => ⟨h.1, h.2.2⟩
/-- **The premises on two views can be met.** On such an engine take the first views of two requests on one attempt each, among the holders 0, 1
and 2, with the same layouts. They are two views at Top among `2f + 1` online parties, holder 1 lies outside `C⁺`, and a bundle is sent on both
views with the same zeros, where each honest member alone is few enough for the contrast. -/
theorem two_views_met : ∃ (G : Engine four) (a₀ : Fin G.most), G.Fits ∧ G.Sized ∧ G.corrupt = {0} ∧ (1 : Fin 4) ∉ G.plus.1 ∧
    ∀ (ρ : Rule) (m : G.Mem ρ) (t₀ : Vec 6 Fq) (r r' : Request four) l g g', r.O = {0, 1, 2} → r'.O = r.O → r.attempts.length = 1 →
      r'.attempts.length = 1 → AtTop t₀ (m.first r l g) (m.first r' l g') ∧ #(m.first r l g).O = 2 * four.f + 1 ∧ (m.first r l g).Active a₀ ∧
        ∃ n, Abreast t₀ (m.first r l g) (m.first r' l g') (.packed n : G.Elem .two) ∧ ∀ j ∈ ({1, 2} : Finset (Fin 4)),
          Few t₀ (m.first r l g) (.packed n : G.Elem .two) {j} ∧ Few t₀ (m.first r' l g') (.packed n : G.Elem .two) {j} := by
  obtain ⟨G, fits, z, m, -, c, p⟩ := engine_of_four 1 (by decide)
  refine ⟨G, ⟨0, by omega⟩, fits, z, c, p ▸ (by decide : (1 : Fin 4) ∉ ({0} : Finset (Fin 4))), fun ρ x t₀ r r' l g g' o o' one one' => ?_⟩
  have h : AtTop t₀ (x.first r l g) (x.first r' l g') := tops_first x l g g' o'.symm (one.trans one'.symm)
  have act : (x.first r l g).Active (⟨0, by omega⟩ : Fin G.most) := ⟨_, _, rfl, by simp [one], fun _ e => by simp [Mem.first] at e⟩
  have q : (x.first r l g).Sends t₀ (bundleAt t₀ (x.first r l g) ⟨0, by omega⟩ 0 0) := ⟨_, top_mem h.top act 0 0⟩
  have few {u : G.Sight} {e : G.Elem .two} (q : u.Sends t₀ e) (o : u.O = ({0, 1, 2} : Finset (Fin 4))) :
      ∀ j ∈ ({1, 2} : Finset (Fin 4)), Few t₀ u e {j} := fun j hj => ⟨q, o ▸ (by decide : 2 * 1 < #({0, 1, 2} : Finset (Fin 4))),
      o ▸ c ▸ (by decide : ∀ j ∈ ({1, 2} : Finset (Fin 4)), {j} ⊆ ({0, 1, 2} : Finset (Fin 4)) \ {0}) j hj,
      o ▸ c ▸ (by decide : ∀ j : Fin 4, #({j} : Finset (Fin 4)) + #(({0} : Finset (Fin 4)) ∩ {0, 1, 2}) ≤ 2 * 1) j⟩
  exact ⟨h, congrArg card o, act, _, h.abreast _, fun j hj => ⟨few q o j hj, few (h.sends q) (o'.trans o) j hj⟩⟩
end ExactSeeds.Robust.Witness.Controls
