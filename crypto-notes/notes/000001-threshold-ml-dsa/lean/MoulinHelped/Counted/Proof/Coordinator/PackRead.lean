import MoulinHelped.Counted.Proof.Programs.AlgDot
import MoulinHelped.Counted.Proof.Programs.AlgThrough
import MoulinHelped.Counted.Proof.Programs.SeatPackSize
import MoulinHelped.Counted.Proof.Programs.WirePay
import MoulinHelped.Model.Coordinator
open Cost Moulin MoulinMajority MoulinHelped.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters.Pack
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G} {i j : Party G}
open MoulinHelped.Counted.Programs.Pk

abbrev Lane := (ℕ → Twin) × (ℕ → Twin) × Vals × Vals
abbrev lane : Cost.Rep Lane := Cost.both (lower 64 twin) (Cost.both (lower 128 twin) (Cost.both vals vals))
abbrev spot : Cost.Rep (ℕ × ℕ × ℕ × ℕ) := Cost.both (upto 63) (Cost.both (sized 24) (Cost.both (upto 127) (sized 56)))
def dot (L : List Lane) (x : ℕ × ℕ × ℕ × ℕ) : Fp := ((L.map fun y => y.1 x.1 * y.2.2.1 x.2.1).sum +
  if x.1 = 0 then 0 else (L.map fun y => y.2.1 x.2.2.1 * y.2.2.2 x.2.2.2).sum).1
theorem dot_made : Made (2 ^ 11) fun c => ∀ E (z : Cost.Held (Cost.both (many lane 128) spot)), Ev E z.w (dot z.a.1 z.a.2) fp c 820000 :=
  ⟨_, fun E z => by
    have A := ev_dotT (E := E) (v := z.w) (l := z.a.1) (f := fun y => y.1 z.a.2.1) (g := fun y => y.2.2.1 z.a.2.2.1) inferInstance (by decide) fun y _ => Ev.want
    have B := ev_dotT (E := E) (v := z.w) (l := z.a.1) (f := fun y => y.2.1 z.a.2.2.2.1) (g := fun y => y.2.2.2 z.a.2.2.2.2) inferInstance (by decide) fun y _ => Ev.want
    exact Ev.le ((ev_pair (ev_pair A B) (inferInstance : Ev E z.w z.a.2.1 _ _ _)).once (f := fun y : (Twin × Twin) × ℕ => (y.1.1 + if y.2 = 0 then 0 else y.1.2).1)
      fun y => Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def lanes (t : Task G) (x y : Party G → Vals) : List Lane :=
  t.partyList.map fun i => (fun s => MoulinMajority.weight G.point t.parties i (slotAt s), fun e => (G.point i : Twin) ^ e, x i, y i)
def cover (t : Task G) (live : ℕ → ℕ) (n j : ℕ) : ℕ := if n = 5 ∧ j < polysPerVector t then
    Packed.width t * (polysPerUnit t * (j / polysPerUnit t / Packed.width t) + j % polysPerUnit t) + j / polysPerUnit t % Packed.width t
  else if j < ahead t n ∨ n = 11 ∧ 2 * attemptGroups t ≤ j then Packed.width t * mixing t +
    if n = 6 then 11 * polysPerUnit t * live (j / (11 * polysPerUnit t)) + j % (11 * polysPerUnit t) else 11 * polysPerUnit t * t.candidates + j - 2 * attemptGroups t
  else Packed.width t * (mixing t + tied t) + start t n + j - ahead t n
theorem cover_eq (r : Broadcast G) (n j : ℕ) : coverOf t r n j = cover t (candidateOf t r) n j := rfl
def spotOf (t : Task G) (e j s : ℕ) : ℕ × ℕ × ℕ × ℕ := (s, j, e % Packed.width t, (t.slots - 1) * (e / Packed.width t) + s - 1)
def told (h : RoundLog G) (i : Party G) : Vals := h.rounds[1]?.elim 0 fun y => (y.1 i).toCoordinator
def lives (t : Task G) (h : RoundLog G) : ℕ → ℕ := candidateOf t (h.rounds[2]?.elim {} (·.2.broadcast))
theorem read_eq (h : RoundLog G) (y : Party G → Message G) (j : ℕ) : h.read t n y j s =
    dot (lanes t (fun i => (y i).covered) (told h)) (spotOf t (cover t (lives t h) n j) j s) := by
  have e (f : Party G → Twin) : (t.partyList.map f).sum = ∑ i ∈ t.parties, f i := (Lists.sort t.parties).sum f
  unfold RoundLog.read dot lanes spotOf lives through outputs
  rw [List.map_map, List.map_map, e, e, cover_eq]
  simp only [Function.comp_def, Finset.sum_apply, Prod.fst_add, Pi.smul_apply, smul_eq_mul]
  congr 1
  split_ifs
  · simp
  · refine congrArg _ (sum_congr rfl fun i _ => congrArg _ ?_)
    unfold told; cases h.rounds[1]? <;> rfl
theorem cover_made : Made (2 ^ 14) fun c => ∀ (G : Setup) E (z : Cost.Held (Cost.both (dims (G := G)) (Cost.both (table (upto 63)) (Cost.both (upto long) (sized 24))))),
    Ev E z.w (cover z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) (sized 44) c (2 ^ 15) :=
  ⟨_, fun G E z => Ev.le (Ev.within (by unfold cover; exact Ev.wantCode) (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

def reads (t : Task G) (L : List Lane) (live : ℕ → ℕ) (n x : ℕ) : Fp := dot L (spotOf t (cover t live n (x / t.slots)) (x / t.slots) (x % t.slots))
theorem shown_all [Fair G] (h : t.Ok) (n : ℕ) : t.slots * openedIn t n ≤ 2534408 := by
  have := B_le h; have := T_le h
  have r : Pk.rows n ≤ 373 := by unfold Pk.rows; split_ifs <;> omega
  have := Nat.mul_le_mul r (T_le h).2
  simp only [openedIn, ahead, zeroed_eq, roots]
  split_ifs <;> simp only [Nat.mul_add, Nat.mul_left_comm t.slots] <;> omega
theorem reads_made : Made (2 ^ 15) fun c => ∀ (G : Setup) E (z : Cost.Held (Cost.both (dims (G := G)) (Cost.both (many lane 128) (Cost.both (table (upto 63)) (upto long))))),
    Ev E z.w (below (z.a.1.slots * openedIn z.a.1 z.a.2.2.2) (reads z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2)) (table fp) c (2 ^ 41) := by
  apply Exists.intro; refine ⟨fun G E z => ?_, ?_⟩
  · have := z.ok.1.1; have ok := z.ok.1.2.1
    apply Ev.le
    · apply ev_table (N := 2534408) (Ev.upto Ev.wantCode (shown_all ok _)) (h0 := fun x e => by rw [below, if_neg (not_lt.2 e)]; exact Blank.out)
      intro x e; rw [below, if_pos e]
      have W := width_le ok (by rw [packed_cap fun g => by simp [g] at e]; decide)
      have J : Ev E (pair z.w x.w) (x.a / z.a.1.slots) (sized 24) _ _ := Ev.within Ev.wantCode (by decide +kernel)
      apply (call1 (f := fun y : Task G × (ℕ → ℕ) × ℕ × ℕ => cover y.1 y.2.1 y.2.2.1 y.2.2.2) (cover_made.spec G E)
        (ev_pair (Ev.want (e := z.a.1) (r := dims)) (ev_pair (Ev.want (e := z.a.2.2.1) (r := table (upto 63))) (ev_pair (Ev.want (e := z.a.2.2.2) (r := upto long)) J)))).keep
      intro u p
      unfold reads; generalize cover _ _ _ _ = y at p
      have : Has _ y u := ⟨p⟩
      have S : Ev E (pair (pair z.w x.w) u) (x.a % z.a.1.slots) (upto 63) _ _ := Ev.upto Ev.wantCode (by
        have := slots_le ok; have := Nat.mod_lt x.a (Nat.pos_of_ne_zero fun g => by simp [g] at e : 0 < z.a.1.slots); omega)
      have A : Ev E (pair (pair z.w x.w) u) (y % Packed.width z.a.1) (upto 127) _ _ := Ev.upto Ev.wantCode (by
        have := Nat.mod_lt y (by omega : 0 < Packed.width z.a.1); omega)
      have B : Ev E (pair (pair z.w x.w) u) ((z.a.1.slots - 1) * (y / Packed.width z.a.1) + x.a % z.a.1.slots - 1) (sized 56) _ _ := Ev.within Ev.wantCode (by decide +kernel)
      exact call2 (f := dot) (dot_made.spec E) (Ev.want (e := z.a.2.1) (r := many lane 128)) (ev_pair S (ev_pair J.inRound (ev_pair A B)))
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Pack
