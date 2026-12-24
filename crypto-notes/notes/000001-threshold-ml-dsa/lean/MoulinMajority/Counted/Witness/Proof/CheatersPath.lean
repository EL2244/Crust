import Common.Tools.GaussMeasure
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
import MoulinMajority.Counted.Cheaters
import MoulinMajority.Counted.Witness.Proof.CheatersGate
import MoulinMajority.Counted.Witness.Proof.LibraryWinShort
import MoulinMajority.Witness.OnBytes.MachVTop
import MoulinMajority.Witness.OnBytes.RunBytesAll
import MoulinMajority.Witness.OnBytes.RunScriptAll
import MoulinMajority.Witness.OnBytes.RunWalkAll
open Common.Hop MoulinMajority.Approvals
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Cheaters.Witness
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.OnBytes
open MoulinMajority.Approvals (Does hashOf)
open Moulin.Proof.Box (Ora)
open Cost.Data (code)
open MoulinMajority.Counted.Witness (Mv Short short_roster short_start short_reply common_le private_le)

inductive Step | mv (m : Mv Tri) | key (j : Sit) (d : Bytes)
def Step.call : Step → Call Tri | mv m => .inl m.call | key j d => .inr (.inl (.key j d))
def Step.duty : Step → Approvals.Call Tri | mv m => .inr m.real | key j d => .inl (.key j d)
def Step.Short (x : Step) : Prop := (code x.call).size ≤ 2 ^ 31
theorem short_mv {m : Mv Tri} (h : Witness.Short m) : (Step.mv m).Short := by
  have : (code m.call).size ≤ 2 ^ 30 := h
  show 1 + (code m.call).size + 1 ≤ _; omega
theorem short_key {pk : Sit → Bytes} (h : Run.Keys pk) (j : Sit) : (Step.key j (rosterOf pk)).Short := by
  have a : Nat.size 2 + 1 + (Nat.size 0 + 1 + (code (rosterOf pk)).size + 1) + 1 ≤ 2 ^ 30 := short_roster h
  have := Witness.seat_size j
  show 2 + (1 + (1 + (j.val.size + 1 + (code (rosterOf pk)).size + 1) + 1) + 1) + 1 ≤ _; omega
variable (tab : Wit.Tab kit)
def oAt (z : Ora) : z.Ans := tab (.inl (.inr (.inr z)))
def hAt (x : Bytes) : Dig := tab (Wit.funAt kit (.hash x))
def mvAt (x : ByteMove Tri) (s : Wit.St kit) (y : x.Reply) (s' : Wit.St kit) : Prop := Wit.Answers kit tab s x y s'
inductive Trail : Hosts Tri → Wit.St kit → List Step → Hosts Tri → Wit.St kit → Prop
  | nil (d s) : Trail d s [] d s
  | cons {d s x d₁ s₁ l d' s'} : Passes (oAt tab) (hAt tab) (mvAt tab) (Step.duty x) d s d₁ s₁ → Trail d₁ s₁ l d' s' → Trail d s (x :: l) d' s'
variable {tab} {g : Oracles} {h : Bytes → Dig} {L : Run.Low Run.Below g h} {pk : Sit → Bytes}
theorem Trail.snoc {d s l d' s' x d'' s''} (p : Trail tab d s l d' s') (a : Passes (oAt tab) (hAt tab) (mvAt tab) (Step.duty x) d' s' d'' s'') :
    Trail tab d s (l ++ [x]) d'' s'' := by
  induction p with
  | nil => exact .cons a (.nil ..)
  | cons b _ ih => exact .cons b (ih a)
def Went (tab : Wit.Tab kit) (pk : Sit → Bytes) (n : ℕ) (d : Hosts Tri) (w : Wires Tri) (m : Run.Below) : Prop := ∃ s₀ l,
  (pk, s₀) ∈ (fixed tab (raise ((Wit.Γ kit).first ()))).support ∧ Trail tab { pk := pk } s₀ l d ((w, m.1), m.2) ∧
    l.length = n ∧ ∀ x ∈ l, x.Short
theorem Went.step {n d w m d' w' m'} {x : Step} (a : Went tab pk n d w m)
    (t : Passes (oAt tab) (hAt tab) (mvAt tab) x.duty d ((w, m.1), m.2) d' ((w', m'.1), m'.2)) (s : x.Short) : Went tab pk (n + 1) d' w' m' :=
  let ⟨s₀, l, b, c, e, f⟩ := a
  ⟨s₀, _, b, c.snoc t, by simp [e], fun z hz => (List.mem_append.1 hz).elim (f z) fun hz => List.mem_singleton.1 hz ▸ s⟩
theorem start_step (W : Walks) (u : Sound tab L) (ky : Run.Keys pk) (ey : yOf h pk = hashOf (hAt tab) "cohort" [rosterOf pk]) (j : Sit) {d w m n}
    (b : Begun tab L pk j.val w m) (a : Went tab pk n d w m) (k : Gate (yOf h pk) 0 j.val d) :
    ∃ d' w' m', Begun tab L pk (j.val + 1) w' m' ∧ Went tab pk (n + 2) d' w' m' ∧ Gate (yOf h pk) 0 (j.val + 1) d' := by
  obtain ⟨b1, ⟨rfl, b2⟩, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := b
  have lt : j.val < 3 := j.2
  have e : Does g (.start j tK) (L.core m) (.sent {}) ((L.core m).1.begun Task.plan j tK, (L.core m).2) :=
    does_start ⟨tK_ok, by simp [Task.parties, Task.receivers, on_zero, show Tri.corrupt = ∅ from rfl], by rw [b9]; show _ < 64; omega, rfl, fun l => by
      have := leads_zero (t := tK) on_zero l
      rw [List.length_eq_zero_iff.1 (b9.trans this)]; decide⟩
  obtain ⟨y, l, m', t, c, kp, r⟩ := W.2.1 _ g h L w m j _ tK _ _ ⟨ky, b2, .inl ⟨rfl, rfl⟩⟩ (fun _ => by omega) e
  obtain ⟨d₁, d', p₁, p₂, k'⟩ := gate_start (o := oAt tab) (mv := mvAt tab) j ey k (answers u trivial t)
  refine ⟨d', _, m', ⟨b1.step u t, ⟨rfl, b2⟩, b3, by simp [b4], by have := kp.1; simp [Task.attempts] at this; omega, ?_⟩,
    (a.step (x := .key j _) p₁ (short_key ky j)).step (x := .mv (.start j _)) p₂ (short_mv (short_start j List.length_ofFn)), k'⟩
  rw [c]
  refine ⟨b6, b7, b8, by simp [World.begun, b9], fun c a e => (get_snoc e).elim (b10 c a) fun e => ⟨j, (e.1.trans b9).symm, e.2⟩,
    fun c l' e => (get_snoc e).elim (b11 c l') fun ⟨e₁, e₂⟩ => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -, r13, r14, -⟩ := r
  subst e₂ e₁
  exact ⟨r1 ▸ b4.symm, r2, r3, by rw [r4, b9, b4], by rw [r5, b9, b4], r6, r7, r8, r9, r10, r11, r1 ▸ r13 rfl,
    List.length_eq_zero_iff.1 (by simpa [show tK.candidates = 0 from rfl] using r14)⟩
theorem started (W : Walks) (u : Sound tab L) (ky : Run.Keys pk) {m}
    (f : (pk, ({ pk := pk }, m.1), m.2) ∈ (fixed tab (raise ((Wit.Γ kit).first ()))).support) (c : L.core m = .init) (r : 6 ≤ L.room m) :
    ∃ d w m, Begun tab L pk 3 w m ∧ Went tab pk 7 d w m ∧ Gate (yOf h pk) 0 3 d := by
  obtain ⟨m', t, c', kp⟩ := W.1 _ g h L { pk := pk } m ky rfl rfl
  have b : Begun tab L pk 0 _ m' := ⟨Got.step u ⟨_, [], f, .nil _⟩ t, ⟨rfl, rfl⟩, rfl, rfl, by have := kp.1; omega, by rw [c', c]; exact
    ⟨rfl, rfl, rfl, rfl, by simp [GameState.init], by simp⟩⟩
  have an := answers u (x := .committee 0 (rosterOf pk)) trivial t
  have ey : yOf h pk = hashOf (hAt tab) "cohort" [rosterOf pk] := by
    have := congrArg (·.2.1.1.committees) ((Wit.answers_roster ..).1 an)
    simp only [Wit.rosterStep] at this
    split_ifs at this
    · exact (Prod.mk.inj (Prod.mk.inj (List.cons.inj this).1).2).2
  obtain ⟨d, p, k⟩ := gate_roster (o := oAt tab) (h := hAt tab) (mv := mvAt tab) (pk := pk) an
  have a := Went.step (x := .mv (.roster 0 _)) ⟨_, [], f, .nil .., rfl, nofun⟩ p (short_mv (short_roster ky))
  obtain ⟨_, _, _, b, a, k⟩ := start_step W u ky ey ⟨0, by decide⟩ b a (ey ▸ k)
  obtain ⟨_, _, _, b, a, k⟩ := start_step W u ky ey ⟨1, by decide⟩ b a k
  exact start_step W u ky ey ⟨2, by decide⟩ b a k
theorem replied {S : Script} {ct y y'} (W : Walks) {L : Run.Low Run.Below S.g h} (u : Sound tab L) (F : (lap S ct y).Fit L)
    (first : ∃ d w m, (lap S ct y).Mid L 0 ∅ w m ∧ Went tab pk 7 d w m ∧ Gate y' 0 3 d) :
    ∃ d w m, (lap S ct y).Mid L 27 ∅ w m ∧ Went tab pk 88 d w m := by
  have (n : ℕ) (hn : n ≤ 27) := all_rounds (N := 27) (X := fun n D => ∃ d w m, (lap S ct y).Mid L n D w m ∧
      Went tab pk (7 + 3 * n + #D) d w m ∧ Gate y' (fun j => n + if j ∈ D then 1 else 0) 3 d)
    (fun n hn D j hj ⟨d, w, m, e, a, k⟩ => by
      obtain ⟨z, w', m', l, l', t, e', -⟩ := e.step W.2.2.1 F hn hj
      obtain ⟨A, -, q⟩ := e.1
      obtain ⟨d', p, k'⟩ := gate_reply (o := oAt tab) (h := hAt tab) (mv := mvAt tab) j k j.2 (by simp only [if_neg hj]; omega) (answers u trivial t)
      refine ⟨d', w', m', e', card_insert_of_notMem hj ▸ a.step (x := .mv (.reply j.val _ _)) p
        (short_mv (short_reply j (common_le n _ F.nonce) (private_le n _ j fun i hi => ?_))), ?_⟩
      · obtain ⟨l, -, -, -, -, -, s⟩ := q i
        exact ((s rfl).2 j hi.symm).2
      · convert k' using 1
        funext i
        by_cases e : i = j
        · simp [e, hj]
        · simp [e])
    (fun n hn ⟨d, w, m, e, a, k⟩ => ⟨d, w, m, e.next F hn, by rwa [card_univ, Fintype.card_fin] at a, by simpa using k⟩) first n hn
  obtain ⟨d, w, m, e, a, -⟩ := this 27 le_rfl
  exact ⟨d, w, m, e, a⟩
theorem stored : ∃ tab pk d w m, Wit.Fair kit tab ∧ Went tab pk 88 d w m ∧ m.1.2.2.stored ≠ [] := by
  obtain ⟨g, T, B, rid, wd, key, v, u, -⟩ := keyValues
  obtain ⟨κ, A, q, ⟨pl, -⟩, wide, home, -⟩ := id u
  obtain ⟨tab, h, L, fair, hr, sd, core, ⟨pk, m, f, ky, c, rm⟩, s1, s2, -⟩ := machv_machine.2 g T rid wd pl wide
  obtain ⟨d, w, m, b, a, k⟩ := started walks sd ky f c rm
  obtain ⟨κ, A, q, p, ν, ct, ok, nu, r⟩ := first_round u b
  obtain ⟨d, w, m, ⟨⟨A, ⟨-, -, p⟩, -⟩, -⟩, a⟩ := replied walks sd (lap_fit ct _ ok ⟨s1, s2⟩ hr nu) ⟨d, w, m, r.2.2.2.1, a, k⟩
  exact ⟨tab, pk, d, w, m, fair, a, List.ne_nil_of_mem (core m ▸ (p ⟨0, by decide⟩).2 rfl)⟩
end MoulinMajority.Counted.Cheaters.Witness
