import Proof.Dsa.Settled
/-! # The function that computes μ -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little)
variable [π : Perm]

variable (T : Target) (P : Params) (cm : List Nat → Common)

def muSig : Sig := (@muC Spec.Keccak.onLanes).sig
def muStart : Start := let a := Start.plain muSig.params [2, 4]; ⟨a.strs, given a.st (.lt (atom 1 8) (const 4294967296 8)) true⟩
def muCtx : Ctx := ⟨false, false, false, false, false, false, [], [], [], [], [], [], [], []⟩

def finMu (c : Nat) (s : S) (o : List Str) : Bool :=
  if c = 0 then isBit s (atom 1 8) == some true && notLong s 2 && strAt o 1 == const 1 8 && isMuIn s (· == atom 0 64) (atom 1 8) 2 4 (strAt o 0) else isBit s (atom 1 8) == some false || tooLong s 2

def judgeMu (t : Tree) : Bool :=
  (quiet (marking T P cm muCtx) (opened T P cm muCtx) t muStart.st (names muStart.strs 0) [⟨1, 0, 0⟩, ⟨3, 0, 0⟩, ⟨5, 0, 0⟩]).any (ends finMu)

variable {T P cm}

variable {π}

theorem mu_ready {i} (sh : Shaped (shape muSig.params) i) (pre : muC.pre i) :
    Fine T P cm (i ++ []) muStart.st ∧ Naming (i ++ []) muStart.strs i 0 := by
  obtain ⟨h, n⟩ := plain_start (T := T) (P := P) (cm := cm) (free := [2, 4]) sh fun j hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨rfl, pre.2.1⟩
    · rw [List.mem_singleton.1 hj]; exact ⟨rfl, pre.2.2⟩
  refine ⟨⟨h.n, h.tab, h.known.assume (c := .lt (atom 1 8) (const 4294967296 8)) (v := true) (by rw [List.append_nil, ← sh.length]; rfl) ?_⟩, n⟩
  refine iff_of_true ?_ rfl
  rw [Cond.Holds, const, nat_c8, Str.nat, input_bytes sh (j := 1) (k := 8) rfl]
  exact pre.1

theorem mu_settled (v : Valid P) {t g} (e : judgeMu T P cm t = true) (like : Like muSig g) : Settles (@table · T P cm) t (@muC ·) g := by
  obtain ⟨y, q, fin⟩ := (Option.any_eq_true ..).1 e
  have shaped : ∀ {i}, i.map (·.length) = g.inSizes → Shaped (shape muSig.params) i := like_shaped (g' := g.params) like.2.1 like.2.2
  obtain ⟨ω, h⟩ := calm_of_quiet (fun π : Perm => (sem T P (table T P cm)).sponge) (@table · T P cm) (Alike P muCtx) (fun _ => marking_ok v)
    (fun _ _ => opened_ok v) q (fun (π : Perm) i => i.map (·.length) = g.inSizes ∧ muC.pre i)
    (fun (π : Perm) i => sight (@muC ·) π (Meaning.seen { muC with sig := g } i)) fun π π' i j a b s => by
      obtain ⟨a1, a2⟩ := mu_ready (T := T) (P := P) (cm := cm) (shaped a.1) a.2
      obtain ⟨b1, b2⟩ := mu_ready (T := T) (P := P) (cm := cm) (shaped b.1) b.2
      have li : i.length = 6 := (shaped a.1).length.symm
      have lj : j.length = 6 := (shaped b.1).length.symm
      have sh : [i[1]!, i[3]!, i[5]!] = [j[1]!, j[3]!, j[5]!] := shows_eq a.1 b.1 (Prod.mk.inj s).1
      simp only [List.cons.injEq, and_true] at sh
      refine ⟨_, _, ⟨a1, b1, fun d hd => ?_, rfl, rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩, names_ok (σ := []) a2, names_ok (σ := []) b2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> refine ⟨by simp [li], rfl, fun _ => ?_⟩ <;> rw [whole_at (by simp [li]), whole_at (by simp [lj])]
      · exact sh.1
      · exact sh.2.1
      · exact sh.2.2
  refine ⟨ω, fun π i l p => h π i _ ⟨l, p⟩ ?_⟩
  have sh := shaped l
  obtain ⟨a1, a2⟩ := mu_ready (T := T) (P := P) (cm := cm) sh p
  have li : i.length = 6 := sh.length.symm
  refine passes_ok (C := muCtx) (fin := finMu) v (by rw [passes, quiet_walk _ q]; exact fin) a1 a2 fun c s o ε h _ e => ?_
  rw [List.append_assoc] at h ⊢
  have bit : (atom 1 8).nat (i ++ ([] ++ ε)) = little i[1]! := by rw [Str.nat, input_bytes sh (j := 1) (k := 8) rfl]
  unfold finMu at e
  split <;> rename_i z <;> simp only [z, ite_true, ite_false, notLong, tooLong, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at e
  · refine ⟨bit ▸ (isBit_ok h e.1.1.1).2 rfl, (long_ok h (by omega) e.1.1.2.1 e.1.1.2.2).2 rfl, by rw [← nat_at, e.1.2]; exact nat_c8 1, ?_⟩
    rw [vals_at, isMuIn_ok h (fun x q => by rw [eq_of_beq q]) rfl e.2, input_bytes sh (j := 0) (k := 64) rfl, input_bytes sh (j := 1) (k := 8) rfl,
      whole_at (by omega), whole_at (by omega)]
    have l8 : i[1]!.length = 8 := by rw [← input_bytes sh (j := 1) (k := 8) rfl [], length_bytes]; rfl
    have : ∀ v, [(word v)[0]!] = integerToBytes v 1 := fun v => congrArg ([·]) (BitVec.eq_of_toNat_eq (by simp [word]))
    rw [← this (little i[1]!), ← word_of l8]
  · exact e.imp (fun e => bit ▸ Nat.lt_of_not_le (mt (isBit_ok (v := false) h e).1 nofun))
      fun e => Nat.le_of_not_lt (mt (long_ok (v := false) h (by omega) e.1 e.2).1 nofun)

end PQ.Dsa
