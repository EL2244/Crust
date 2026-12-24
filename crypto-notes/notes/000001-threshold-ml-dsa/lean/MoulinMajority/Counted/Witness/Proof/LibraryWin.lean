import Moulin.Counted.ControlFloors
import MoulinMajority.Counted.Witness.Proof.LibraryWinShort
import MoulinMajority.Witness.OnBytes.MachVTop
import MoulinMajority.Witness.OnBytes.RunBytesAll
import MoulinMajority.Witness.OnBytes.RunScriptAll
import MoulinMajority.Witness.OnBytes.RunWalkAll
open Common.Hop Cost
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Witness
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.OnBytes
open MoulinMajority.Approvals (Does hashOf)
open Cost.Data (code)
variable {tab : Wit.Tab kit} {g : Oracles} {h : Bytes → Dig} {L : Run.Low Run.Below g h} {pk : Sit → Bytes}

def Went (tab : Wit.Tab kit) (pk : Sit → Bytes) (n : ℕ) (w : Wires Tri) (m : Run.Below) : Prop := ∃ s₀ l,
  (pk, s₀) ∈ (fixed tab (raise ((Wit.Γ kit).first ()))).support ∧ Trail kit tab s₀ l ((w, m.1), m.2) ∧ l.length = n ∧ ∀ x ∈ l, Short x
theorem Went.step (u : Sound tab L) {n w m w' m'} {x : Mv Tri} {y} (a : Went tab pk n w m) (t : L.Makes x.real (w, m) y (w', m'))
    (s : Short x) : Went tab pk (n + 1) w' m' :=
  let ⟨s₀, l, b, c, d, e⟩ := a
  ⟨s₀, _, b, c.snoc (OnBytes.answers u (by cases x <;> trivial) t), by simp [d], fun z hz =>
    (List.mem_append.1 hz).elim (e z) fun hz => List.mem_singleton.1 hz ▸ s⟩
theorem start_step (W : Walks) (u : Sound tab L) (ky : Run.Keys pk) (j : Sit) {w m n} (b : Begun tab L pk j.val w m) (a : Went tab pk n w m) :
    ∃ w' m', Begun tab L pk (j.val + 1) w' m' ∧ Went tab pk (n + 1) w' m' := by
  obtain ⟨b1, ⟨rfl, b2⟩, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := b
  have lt : j.val < 3 := j.2
  have d : Does g (.start j tK) (L.core m) (.sent {}) ((L.core m).1.begun Task.plan j tK, (L.core m).2) :=
    does_start ⟨tK_ok, by simp [Task.parties, Task.receivers, on_zero, show Tri.corrupt = ∅ from rfl], by rw [b9]; show _ < 64; omega, rfl, fun l => by
      have := leads_zero (t := tK) on_zero l
      rw [List.length_eq_zero_iff.1 (b9.trans this)]; decide⟩
  obtain ⟨y, l, m', t, c, kp, r⟩ := W.2.1 _ g h L w m j _ tK _ _ ⟨ky, b2, .inl ⟨rfl, rfl⟩⟩ (fun _ => by omega) d
  refine ⟨_, m', ⟨b1.step u t, ⟨rfl, b2⟩, b3, by simp [b4], by have := kp.1; simp [Task.attempts] at this; omega, ?_⟩,
    a.step u (x := .start j _) t (short_start j List.length_ofFn)⟩
  rw [c]
  refine ⟨b6, b7, b8, by simp [World.begun, b9], fun c a e => (get_snoc e).elim (b10 c a) fun e => ⟨j, (e.1.trans b9).symm, e.2⟩,
    fun c l' e => (get_snoc e).elim (b11 c l') fun ⟨e₁, e₂⟩ => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -, r13, r14, -⟩ := r
  subst e₂ e₁
  exact ⟨r1 ▸ b4.symm, r2, r3, by rw [r4, b9, b4], by rw [r5, b9, b4], r6, r7, r8, r9, r10, r11, r1 ▸ r13 rfl,
    List.length_eq_zero_iff.1 (by simpa [show tK.candidates = 0 from rfl] using r14)⟩
theorem started (W : Walks) (u : Sound tab L) (ky : Run.Keys pk) {m}
    (f : (pk, ({ pk := pk }, m.1), m.2) ∈ (fixed tab (raise ((Wit.Γ kit).first ()))).support) (c : L.core m = .init) (r : 6 ≤ L.room m) :
    ∃ w m, Begun tab L pk 3 w m ∧ Went tab pk 4 w m := by
  obtain ⟨m', t, c', kp⟩ := W.1 _ g h L { pk := pk } m ky rfl rfl
  have b : Begun tab L pk 0 _ m' := ⟨Got.step u ⟨_, [], f, .nil _⟩ t, ⟨rfl, rfl⟩, rfl, rfl, by have := kp.1; omega, by rw [c', c]; exact
    ⟨rfl, rfl, rfl, rfl, by simp [GameState.init], by simp⟩⟩
  have a := Went.step u (x := .roster 0 _) ⟨_, [], f, .nil _, rfl, nofun⟩ t (short_roster ky)
  obtain ⟨_, _, b, a⟩ := start_step W u ky ⟨0, by decide⟩ b a
  obtain ⟨_, _, b, a⟩ := start_step W u ky ⟨1, by decide⟩ b a
  exact start_step W u ky ⟨2, by decide⟩ b a
theorem replied {S : Script} {ct y} (W : Walks) {L : Run.Low Run.Below S.g h} (u : Sound tab L) (F : (lap S ct y).Fit L)
    (first : ∃ w m, (lap S ct y).Mid L 0 ∅ w m ∧ Went tab pk 4 w m) : ∃ w m, (lap S ct y).Mid L 27 ∅ w m ∧ Went tab pk 85 w m :=
  all_rounds (N := 27) (X := fun n D => ∃ w m, (lap S ct y).Mid L n D w m ∧ Went tab pk (4 + 3 * n + #D) w m)
    (fun n hn D j hj ⟨w, m, d, a⟩ => by
      obtain ⟨z, w', m', l, l', t, d', -⟩ := d.step W.2.2.1 F hn hj
      obtain ⟨A, -, q⟩ := d.1
      refine ⟨w', m', d', card_insert_of_notMem hj ▸ a.step u (x := .reply j.val _ _) t
        (short_reply j (common_le n _ F.nonce) (private_le n _ j fun i hi => ?_))⟩
      obtain ⟨l, -, -, -, -, -, s⟩ := q i
      exact ((s rfl).2 j hi.symm).2)
    (fun n hn ⟨w, m, d, a⟩ => ⟨w, m, d.next F hn, by rwa [card_univ, Fintype.card_fin] at a⟩) first 27 le_rfl
theorem stored : ∃ tab pk w m, Wit.Fair kit tab ∧ Went tab pk 85 w m ∧ m.1.2.2.stored ≠ [] := by
  obtain ⟨g, T, B, rid, wd, key, v, u, -⟩ := keyValues
  obtain ⟨κ, A, q, ⟨pl, -⟩, wide, home, -⟩ := id u
  obtain ⟨tab, h, L, fair, hr, sd, core, ⟨pk, m, f, ky, c, rm⟩, s1, s2, -⟩ := machv_machine.2 g T rid wd pl wide
  obtain ⟨w, m, b, a⟩ := started walks sd ky f c rm
  obtain ⟨κ, A, q, p, ν, ct, ok, nu, r⟩ := first_round u b
  obtain ⟨w, m, ⟨⟨A, ⟨-, -, p⟩, -⟩, -⟩, a⟩ := replied walks sd (lap_fit ct _ ok ⟨s1, s2⟩ hr nu) ⟨w, m, r.2.2.2.1, a⟩
  exact ⟨tab, pk, w, m, fair, a, List.ne_nil_of_mem (core m ▸ (p ⟨0, by decide⟩).2 rfl)⟩
theorem wins_of (h : ∃ D, Samples D (1 / 2 ^ 1000)) : Wins := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨tab, pk, w, m, fair, ⟨s₀, l, f, p, len, short⟩, e⟩ := stored
  obtain ⟨y, r, e⟩ := List.exists_cons_of_ne_nil e
  let a : Win := .shareModQ 0 fun k => (y.2.2 k).2
  refine ⟨Tri, kit, D, foe a l, ⟨machv_machine.1, le_rfl, hD, by decide, fun j => (Nat.div_le_self ..).trans_lt (j.2.trans (by decide)),
    fun _ => by show 3 < _; decide, fun s => ?_⟩, by decide, ?_, foe_caps a l, fun i => ?_, fun b => ?_⟩
  · show (List.ofFn s ++ List.replicate 1504 0).length ≤ _ ∧ (List.ofFn s).length ≤ _
    rw [List.length_append, List.length_ofFn, List.length_replicate]; omega
  · rw [foe_shadow]
    refine tells_brief len.le short ?_
    have := Core.fun_size (fun k : Fin _ => ((y.2.2 k).2 : Fq) : Vec 5 Fq) fun _ => Core.fq_size _
    show Nat.size 3 + 1 + (Nat.size 0 + 1 + (code (fun k : Fin _ => ((y.2.2 k).2 : Fq) : Vec 5 Fq)).size + 1) + 1 ≤ 2 ^ 30
    rw [show Nat.size 3 = 2 from rfl, Nat.size_zero]; omega
  · rw [foe_shadow]; exact tells_calls a (List.countP_eq_zero.2 fun m _ => by simp [m.no_ora]).le
  · rw [foe_shadow]
    refine win_pos fair f p (congrArg pure (decide_eq_true ⟨y, ?_, fun _ => rfl⟩))
    show m.1.2.2.stored[0]? = some y
    rw [e]; rfl
end MoulinMajority.Counted.Witness
