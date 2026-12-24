-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.ShapeSent`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.Shape
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} (g : Oracles) (C : Crowd G) (i : Party G) (d : Transcript G)

def Crowd.sent : Outgoing G OutputShares := match C.t with
  | .keygen _ => match C.at d with
    | 0 => keySent C.t i
    | 1 => upList i C.t.parties C.t.parties (· .seedCoin) .other
    | 2 => spreadSent C.t (1536, 0) (publicVectorShares (C.A g)) .other
    | 3 => restSent C.t i (1536, 0) (codeword C.t.f (C.Tz g) (G.point i)) (keyMore (C.W g))
    | n => if n < 8 then C.tagSent i d (n - 2) else { echo := C.stores }
  | .batch _ key _ => match C.at d with
    | 0 => spreadSent C.t (2816, 0) (fun o => o .key - o .keyMask) .other
    | 1 => restSent C.t i (2816, 0) (codeword C.t.f C.diff (G.point i)) 0
    | 4 => spreadSent C.t (0, 1536 * (C.ts d).length) (signW (g (.a key.rho)) (C.ts d))
        (.w (g (.a key.rho)) ((C.pool g key).on (C.ts d)))
    | 5 => restSent C.t i (0, 1536 * (C.ts d).length) (codeword C.t.f (C.w g d key) (G.point i)) 0
    | 6 => upList i C.t.parties C.t.parties (gvPoints C.t (C.pool g key).maskedKey (C.c g d key) (C.live g d key)) (.testValue (C.c g d key))
    | 7 => upList i C.t.parties C.t.parties (accPoints C.t (C.live g d key) (gvOf (C.live g d key) (C.gv g d key)))
        (.accept (gvOf (C.live g d key) (C.gv g d key)))
    | 8 => C.zSent g d key
    | _ => { echo := C.t.parties }
  | .reshare _ _ ρ => match C.at d with
    | 0 => handSent C.t i ρ
    | n => if n < 5 then C.tagSent i d (n + 1) else { echo := C.stores }
variable {g C i d} {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} {l : List Ask}
  {p : PostCommit G (Option ReadyBatch)}
theorem Crowd.does_fly (h : (C.flow g i d).head g = .send f k) : C.Does g i d (.send f k) ((C.flow g i d).asks g) := h ▸ C.does g i d
theorem Crowd.plain_cases (h : ¬ C.t matches .batch ..) : (∃ ρ, C.t = .keygen ρ) ∨ ∃ S key ρ, C.t = .reshare S key ρ := by
  rcases e : C.t with _ | _ | _ <;> simp_all
theorem Crowd.sent_tag (h : ¬ C.t matches .batch ..) {k : ℕ} (hk : k ∈ Icc 2 5) (hn : C.at d = C.lag k) :
    C.sent g i d = C.tagSent i d k ∧ C.echo (C.at d) = C.t.testers := by
  obtain ⟨h2, h5⟩ := mem_Icc.1 hk
  rcases Crowd.plain_cases h with ⟨ρ, h⟩ | ⟨S, key, ρ, h⟩
  · rw [Crowd.lag_make h] at hn
    unfold Crowd.sent Crowd.echo; rw [hn, h, testers_make]
    interval_cases k <;> exact ⟨rfl, rfl⟩
  · rw [Crowd.lag_hand h] at hn
    unfold Crowd.sent Crowd.echo; rw [hn]; simp only [h]
    interval_cases k <;> exact ⟨rfl, rfl⟩
theorem Crowd.sent_store (h : ¬ C.t matches .batch ..) (hn : C.at d = C.lag 6) :
    C.sent g i d = { echo := C.stores } ∧ C.echo (C.at d) = C.stores := by
  rcases Crowd.plain_cases h with ⟨ρ, h⟩ | ⟨S, key, ρ, h⟩
  · rw [Crowd.lag_make h] at hn
    unfold Crowd.sent Crowd.echo Crowd.stores; rw [hn, h]; exact ⟨rfl, rfl⟩
  · rw [Crowd.lag_hand h] at hn
    unfold Crowd.sent Crowd.echo Crowd.stores; rw [hn, h]; exact ⟨rfl, rfl⟩
theorem Crowd.Does.sent (h : C.Does g i d (.send f k) l) : f = C.sent g i d ∧ f.echo = C.echo (C.at d) := by
  cases h
  case tag h hk hn _ => exact ⟨(Crowd.sent_tag h hk hn).1.symm, (Crowd.sent_tag (g := g) (i := i) h hk hn).2.symm⟩
  case store h hn _ => exact ⟨(Crowd.sent_store h hn).1.symm, (Crowd.sent_store (g := g) (i := i) h hn).2.symm⟩
  all_goals (have h := ‹C.t = _›; unfold Crowd.sent Crowd.echo; rw [‹C.at d = _›]; generalize C.t = t at h; subst h
             exact ⟨rfl, rfl⟩)
theorem Crowd.sent_of_head (h : (C.flow g i d).head g = .send f k) : f = C.sent g i d := (Crowd.does_fly h).sent.1
theorem Crowd.echo_of_head (h : (C.flow g i d).head g = .send f k) : f.echo = C.echo (C.at d) := (Crowd.does_fly h).sent.2
def Alike' (o o' : OutputShares) : Prop := ∀ x, x ≠ .wideMask → x ≠ .part → o x = o' x
theorem Crowd.record_congr {o o' : OutputShares} (e : Alike' o o') : C.record d o = C.record d o' := by
  unfold Crowd.record; cases C.t <;>
    simp only [handShare, keyTagged, keyWithMasks, e .keyMask nofun nofun, e .key nofun nofun, e .tieMask nofun nofun, e .macKeys nofun nofun]
theorem Crowd.entry_same {o o' : OutputShares} (e : Alike' o o') (k : ℕ) : C.entry d k o = C.entry d k o' := by
  have m : C.more C.r o = C.more C.r o' := by
    unfold Crowd.more; cases C.t <;> simp only [handFit, e .keyMask nofun nofun, e .tagTest nofun nofun, Pi.zero_apply]
  unfold Crowd.entry; split <;>
    simp only [entryCoin, entryKey, entryGap, entryTest, Crowd.record_congr e, m, e .tagTest nofun nofun]
theorem Crowd.entry_congr {o o' : OutputShares} (e : Alike' o o') : ((C.sent g i d).body o).entry = ((C.sent g i d).body o').entry := by
  have m : movedValues o = movedValues o' := by unfold movedValues; rw [e .key nofun nofun, e .tieMask nofun nofun]
  unfold Crowd.sent
  split <;> split <;> (try split_ifs) <;>
    simp only [keySent, upList, spreadSent, restSent, handSent, Crowd.zSent, Crowd.tagSent, Crowd.entry_same e, publicVectorShares, keyMore,
      signW, gvPoints, testShare, accPoints, m, e .seedCoin nofun nofun, e .key nofun nofun, e .quotient nofun nofun, e .testBits nofun nofun,
      e .keyMask nofun nofun, fun τ => e (.nonce τ) nofun nofun, fun τ => e (.cross τ) nofun nofun, fun τ => e (.noise τ) nofun nofun, Pi.zero_apply]
theorem alike_owns (a : OnlineRun G) (u : Vals) : Alike' (C.owns g a + Pi.single .wideMask u) (C.E a.party) := fun x h h' => by
  unfold Crowd.owns; split_ifs <;> simp [h, h']
theorem State.Fine.alike {s : State G} {a : OnlineRun G} (F : s.Fine g C a) : Alike' a.own.2 (C.E a.party) :=
  let ⟨u, hu⟩ := F.own; hu ▸ alike_owns a u

theorem Crowd.store_at {key : KeyInfo} {share : OutputShares → Vals} (h : .store key share ∈ (C.flow g i d).asks g) :
    ¬ C.t matches .batch .. ∧ C.at d = C.lag 6 ∧ wide (C.z d) = 0 ∧ key = C.writes g ∧ share = C.record d := by
  have := C.does g i d
  generalize (C.flow g i d).head g = p, (C.flow g i d).asks g = l at this h
  cases this
  case fail h' => exact absurd (h' _ h) nofun
  all_goals simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, Ask.store.injEq] at h
  exact ⟨‹_›, ‹_›, ‹_›, h.1, h.2⟩
theorem Crowd.store_mem {key : KeyInfo} {share : OutputShares → Vals} (h : .store key share ∈ (C.flow g i d).asks g) :
    (∃ ρ, C.t = .keygen ρ ∧ C.at d = 8 ∧ key = C.made g ∧ share = keyTagged (C.rep d 1).sum) ∨
    ∃ S key' ρ, C.t = .reshare S key' ρ ∧ C.at d = 5 ∧ key = C.moved key' ρ ∧ share = handShare (C.rep d 1).sum := by
  obtain ⟨nb, hn, -, rfl, rfl⟩ := Crowd.store_at h
  unfold Crowd.writes Crowd.record
  rcases Crowd.plain_cases nb with ⟨ρ, h⟩ | ⟨S, key, ρ, h⟩
  · exact .inl ⟨ρ, h, hn.trans (Crowd.lag_make h 6), by rw [h], by rw [h]⟩
  · exact .inr ⟨S, key, ρ, h, hn.trans (Crowd.lag_hand h 6), by rw [h], by rw [h]⟩
theorem Crowd.store_no {key : KeyInfo} {share : OutputShares → Vals} (h : .store key share ∈ (C.flow g i d).asks g) : key.runNo = C.no := by
  rcases Crowd.store_mem h with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩ <;> rfl
theorem Crowd.store_congr {key : KeyInfo} {share : OutputShares → Vals} (h : .store key share ∈ (C.flow g i d).asks g) {o o' : OutputShares}
    (e : Alike' o o') : share o = share o' := (Crowd.store_at h).2.2.2.2 ▸ Crowd.record_congr e
theorem Crowd.store_head {key : KeyInfo} {share : OutputShares → Vals} (h : .store key share ∈ (C.flow g i d).asks g) :
    (C.flow g i d).asks g = [.store key share] ∧ ∃ f k, (C.flow g i d).head g = .send f k := by
  have := C.does g i d
  generalize (C.flow g i d).head g = p, (C.flow g i d).asks g = l at this h
  cases this
  case fail h' => exact absurd (h' _ h) nofun
  all_goals simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at h
  exact ⟨by rw [h], _, _, rfl⟩
theorem Crowd.spend_of {S key K} (h : C.t = .batch S key K) (h3 : C.at d = 3) :
    (C.flow g i d).asks g = [.spend key (g (.a key.rho)) (C.msg d)] ∧ ∃ k, (C.flow g i d).head g = .send { echo := C.t.parties } k := by
  unfold Crowd.flow; rw [h3]; generalize C.t = t at h; subst h; exact ⟨rfl, _, rfl⟩
theorem Crowd.done_pool {b : Option ReadyBatch} (h : (C.flow g i d).head g = .done b) :
    ∀ p, b = some p → ∃ S key K, C.t = .batch S key K ∧ C.at d = 2 ∧ p = C.pool g key := by
  have := C.does g i d
  rw [h] at this
  generalize (C.flow g i d).asks g = l at this
  cases this <;> intro p e <;> cases e
  exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩
theorem Crowd.not_two (h : (C.flow g i d).head g = .send f k) (hb : C.t matches .batch ..) : C.at d ≠ 2 := by
  have := Crowd.does_fly h
  generalize (C.flow g i d).asks g = l at this
  cases this
  case tag => exact absurd hb ‹_›
  case store => exact absurd hb ‹_›
  all_goals simp_all
end MoulinHelped.Adaptive
