import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WirePut
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.WireDrop
/-! # The fall of a host on the wire -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Wire (tupCons tupNil tupTag)
variable {G : Setup} {k : Kit G} {E : Library} {δ : ENNReal} {X : Type} {v : Val} {c c' : Code} {d i m m' n β π : ℕ} {s x : Wires G}
  {S S' : Cost.Rep (Wires G)} {F : Finset (Party G)}

theorem pot_free {φ : Fees} : (free φ d).pot s = 0 := by simp only [Dues.pot, free, Pi.zero_apply, List.map_const', List.sum_replicate, smul_zero, add_zero]
/-- The credit that a step sets free pays d of its steps. -/
theorem wSpend {φ : Dues G} {p : W G X} {r : Cost.Rep X} (e : φ.pot x + d ≤ φ.pot s)
    (h : Wt E δ β (free φ φ.b) v (pin S s) p r (pin S' x) c (n + d)) : Wt E δ β φ v (pin S s) p r S' c n := ⟨fun y t u =>
  (h.out y t u).mono fun a z g ⟨h1, h2, h3⟩ => ⟨h1, h2.1, by rw [pot_free, pot_free] at h3; rw [h2.2, u.2]; omega⟩⟩
theorem evBind {Y : Type} {o : Option X} {q : X → Option Y} {r} (h : Ev E v (o.elim none q) r c m) : Ev E v (o.bind q) r c m := by
  cases o <;> exact h
theorem evJoin [Fair G] {P : Finset (Party G)} (h : Ev E v (P.sort (· ≤ ·)) (many seat i) c m) (h' : Ev E v F flags c' m') :
    Ev E v (F ∪ P) flags (walk c c' (ap .put (.comp .snd .fst) (.pair .snd (.num 1)))) (m + m' + i * (523 + i.size + 23) + 16) :=
  h.walk (m'' := 523) (fun d => table (sized 2) fun j => j ∈ F ∨ j ∈ d) h' (fun _ p j => by simpa using p j)
    (fun d j _ _ u t q p => (evPut (g := fun z => z ∈ F ∨ z ∈ d ++ [j]) (Ev.soFar p) (ev_snd q) (ev_true (p := True) trivial) fun z => by
      by_cases e : z = j <;> simp [e]).as fun _ => id) fun _ p j => by simpa using p j
variable (k)
theorem bears_makes : Makes k (2 ^ 11) (fun _ => Cost.both (flags (G := G)) (seat (G := G)))
    (fun x => #((G.members (G.committee x.2)).filter fun o => o ∈ x.1) ≤ G.f (G.committee x.2)) (fun _ _ => sized 2) ⟨2 ^ 18, 0, 0, 4, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have A : Ev E w (G.f (G.committee x.2)) (upto 63) _ _ := inferInstance
    have := A.as (r' := sized 7) fun _ u => sized_le (by decide +kernel) (upto_sized u)
    exact Ev.wantCode.le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
theorem fall_made : Made (2 ^ 16) fun g => ∀ E β π [Lends E G k β π] δ (φ : Fees) b j (h : Party G), j < 2 ^ 290 →
    Wt E δ β (owed φ b (2 ^ 32 + 8 * π) φ.move) (code h) (wires k β j) (fallHost k h) (fun y => coded (2 ^ 17 * (b + 300)) (Counted.exposed y))
      (wires k β (j + 1)) g (2 ^ 21 + 4 * π + φ.move + Counted.width k * (2 ^ 19 + 4 * π)) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j h hj => ?_, ?_⟩
  · have : Has seat h (code h) := ⟨rfl, seat_size h⟩
    have wide : (Counted.width k).size ≤ 17 := Nat.size_le.2 (by have := L.few.2; omega)
    have wide' := Nat.mul_le_mul_left (Counted.width k) wide
    apply wLe
    · apply wGet; intro s
      apply wOnce (fun _ => _) (L.places h).inRound; rintro ⟨_, u, p⟩ rfl
      have : Has _ _ u := ⟨p⟩
      apply wOnce (fun _ => _) (evJoin (F := s.a.fallen) (P := k.places h) (ev_snd p) inferInstance); rintro ⟨_, u', p'⟩ rfl
      have : Has _ _ u' := ⟨p'⟩
      apply wNeed
      · have := fun z : Held (seat (G := G)) => (bears_makes k).call (E := E) (v := pair (pair (pair (pair (code h) s.w) u) u') z.w)
          (x := (s.a.fallen ∪ k.places h, z.a)) Ev.want
        exact Ev.wantCode.test (and_congr Iff.rfl (and_congr Iff.rfl (bears_iff s.ok.2.2.2.2).symm))
      rintro ⟨e₀, e₁, e₂⟩
      have few := (nears_le (k := k) (h := h) s.a.links).trans s.ok.2.1
      have := Nat.mul_le_mul_left (nears k s.a.links h).length (Nat.size_le.2 (few.trans_lt hj))
      apply wSpend (fall_pays s.ok.2.2.2.2 e₁) (n := 2 ^ 20 + 2 ^ 19 + φ.move + Counted.width k * 2 ^ 10)
      apply wLe
      · apply wBind (pin (wires k β (j + 1)) (dropped k h s.a))
        · have C : Ev E (pair (pair (pair (code h) s.w) u) u') #(k.places h) cnt _ _ :=
            evEq (length_sort (· ≤ ·)).symm (Ev.within Ev.wantCode (by rw [wd_eq]; omega))
          exact wSet 0 (fun _ _ _ => by rw [pot_free, pot_free]) (((Ev.want (e := (s.a, h, #(k.places h), s.a.fallen ∪ k.places h))).comp fun w g =>
            (drop_made k).spec E β π j _ w g s.ok.2 hj e₁ rfl rfl).as fun _ g => ⟨⟨g, (grown_drop s.ok.2 e₀ e₂).mono (Nat.le_succ _)⟩, rfl⟩)
        intro z
        have N : Ev E (pair (pair (pair (pair (code h) s.w) u) u') z.w) (nears k s.a.links h) counters _ _ := evRead inferInstance Ev.wantCode
        have T := (N.as (r' := many cnt _) fun _ => id).revKeep (f := fun i => s.a.links[i]?.bind handed) (s := falling β s.a.fallen) fun i =>
          evBind (q := handed) (evKnown inferInstance evNone fun l e => (handedDown_makes k).call (x := (s.a.fallen, l.a))
            (evSuch (s.ok.2.2.1 _ (List.mem_of_getElem? e)).2.2 Ev.want))
        rw [← touched_eq] at T
        refine wDown (s := 600 + Counted.width k * 258 + (nears k s.a.links h).length * (2 ^ 31 + 1)) (tupTag 9 (tupCons (x := h) (r := seat) Ev.want
          (tupCons (x := (k.places h).sort (· ≤ ·)) (r := many seat (Counted.width k)) Ev.want (tupCons T tupNil)))) ?_
        rintro _ ⟨_, _, rfl, ⟨rfl, t⟩, _, _, rfl, ⟨rfl, u0⟩, _, _, rfl, u1, _, _, rfl, u2, rfl⟩
        have := Narrow'.out _ _ u1; have := Narrow'.out _ _ u2
        exact ⟨⟨_, _, rfl, u1.le (u1.1.trans L.few.2), sort_nodup .., u2.le (u2.1.trans (by omega)), fun l m I e => by
          simpa [origin, Option.mem_def.1 e] using (s.ok.2.2.1 l (List.mem_of_mem_filter m)).2.2⟩, by simp [Val.fst, Linking.Vault.isOra],
          by simp only [Val.size, Nat.size_zero] at *; omega⟩
      · simp only [← nears_length, vaultPort, port, free, owed, Poly.pure, Nat.mul_add, Nat.add_mul, Nat.zero_mul, Nat.mul_zero, Nat.one_mul,
          max_eq_right (show 1 ≤ _ from Nat.le_add_left ..), mul_left_comm _ _ π]; omega
    · repeat grw [max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)]
      simp only [Poly.pure, Nat.mul_add, Nat.zero_mul, Nat.mul_zero, mul_left_comm _ _ π]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Wire
