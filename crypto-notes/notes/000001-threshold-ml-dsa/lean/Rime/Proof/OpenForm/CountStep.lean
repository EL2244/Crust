import Rime.Proof.Functions
import Rime.Proof.OpenForm.Count
import Rime.Proof.OpenForm.Spec
open Rime.Open
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {Q α β : Type} {R : Q → Type} {ℓ : Line} {W : World ℓ.n}
theorem few_step {p : Prog Q R α} {f : α → Prog Q R β} {a n : ℕ} (h : Few p a) (l : a ≤ n) (h' : ∀ x, Few (f x) (n - a)) :
    Few (p >>= f) n := (few_bind h h').mono (by omega)
theorem few_steer {hash : Bytes → Prog Q R Out} (h : ∀ y, Few (hash y) 1) (A t hidden mu V) :
    Few (steer hash A t hidden mu V) 16 :=
  few_step (few_each fun _ => few_map _ (h _)) (by omega) fun _ => few_step (few_each fun _ => few_map _ (h _)) (by omega)
    fun _ => trivial
theorem few_digest {hash : Bytes → Prog Q R Out} (h : ∀ y, Few (hash y) 1) (k m) : Few (digest hash k m) 2 :=
  few_step (h _) (by omega) fun _ => few_step (h _) (by omega) fun _ => trivial
variable (g : Group (setting ℓ W)) (a : Share (setting ℓ W))
theorem few_picks {hash : Bytes → Prog Q R Out} (h : ∀ y, Few (hash y) 1) (c pad) : Few (picks g hash c pad) (ℓ.K * 16) :=
  few_each fun _ => few_steer h ..
theorem few_H (x : Open.Point ℓ W) : Few (Open.H x) 1 := few_call _
theorem few_own (u : Use) : Few (Open.own (ℓ := ℓ) (W := W) u) 1 := few_call _
theorem few_fips (y : Bytes) : Few (Open.fips (ℓ := ℓ) (W := W) y) 1 := few_call _
theorem few_seeds (f : Seed) : Few (seeds g a f) 2 :=
  few_step (few_H _) (by omega) fun _ => few_step (few_own _) (by omega) fun _ => trivial
theorem few_opened (s) : Few (opened g a s) ((ℓ.K + 4) * 2) :=
  few_each fun _ => few_step (few_H _) (by omega) fun _ => few_step (few_H _) (by omega) fun _ => trivial
theorem few_offer : Few (offer g a) (2 * ℓ.K + 11) :=
  few_step (few_sample _) (by omega) fun _ => few_step (few_seeds ..) (by omega) fun _ =>
    few_step (few_opened ..) (by omega) fun _ => few_step (few_H _) (by omega) fun _ => trivial
theorem few_values (k) : Few (values g a k) (3 * ℓ.K + 18) :=
  few_step (few_seeds ..) (by omega) fun _ => few_step (few_opened ..) (by omega) fun _ =>
    few_step (few_H _) (by omega) fun _ => few_step (few_each (a := 1) fun _ => few_H _) (by omega) fun _ =>
    few_step (few_own _) (by omega) fun _ => few_step (few_own _) (by omega) fun _ =>
    few_step (few_H _) (by omega) fun _ => trivial
theorem few_signer (room : Room) (x : Req ℓ W) (s : Open.Link ℓ W) : Few (step g a room x s) (ℓ.n + 20 * ℓ.K + 30) := by
  cases x with
  | offer =>
    rw [Open.step]; split
    · exact few_step (few_offer g a) (by omega) fun _ => trivial
    · trivial
  | commit u salt S =>
    rw [Open.step]; split
    · split
      · refine few_step (few_values ..) (by omega) fun _ => ?_
        split
        · exact few_step (few_offer g a) (by omega) fun _ => trivial
        · trivial
      · trivial
    · trivial
  | reveal u pick cms sealed ctx M =>
    rw [Open.step]; split
    · split
      · refine few_step (few_values ..) (by omega) fun _ => ?_
        dsimp only; split
        · refine few_step (few_digest few_fips ..) (by omega) fun _ => few_step (few_H _) (by omega) fun _ => ?_
          split
          · exact few_step (few_own _) (by omega) fun _ => trivial
          · trivial
        · trivial
      · trivial
    · trivial
  | sign u sd sig =>
    rw [Open.step]; split
    · split
      · refine few_step (few_each (a := 1) fun _ => few_ite (few_H _) trivial) (by omega) fun _ => ?_
        split
        · refine few_step (few_picks g few_fips ..) (by omega) fun _ => few_step (few_values ..) (by omega) fun _ =>
            few_step (few_own _) (by omega) fun _ => few_step (few_each (a := 1) fun m => ?_) (by omega) fun _ => trivial
          cases ‹Fin ℓ.K → Option Pick› m
          · trivial
          · exact few_step (few_H _) le_rfl fun _ => trivial
        · trivial
      · trivial
    · trivial
theorem few_answer (b : Held (setting ℓ W)) (x) : Few (b.answer (T := signer ℓ W) x) 1 := by
  cases x
  exacts [few_call _, few_call _, trivial, trivial]
theorem few_hash (x : Open.Point ℓ W) : Few (hash x) 1 := few_call _
theorem few_stock (y : Bytes) : Few (stock (ℓ := ℓ) (W := W) y) 1 := few_call _
theorem few_content (S c) : Few (content g S c) 3 :=
  few_step (few_digest few_stock ..) (by omega) fun _ => few_step (few_hash _) (by omega) fun _ => trivial
theorem few_judge (off i r b v) : Few (judge off g i r b v) (ℓ.n + 18 * ℓ.K + 13) := by
  unfold judge; split
  · trivial
  · exact few_step (few_hash _) (by omega) fun _ => trivial
  · next c _ _ ns _ =>
    have : ((audited ℓ.K c.pick).zip ns).length ≤ 4 := by rw [List.length_zip, length_audited]; omega
    exact few_step (few_hash _) (by omega) fun _ => few_step (few_content ..) (by omega) fun _ =>
      few_step (few_hash _) (by omega) fun _ => few_step (few_mapM (a := 2) (fun _ =>
        few_step (few_hash _) (by omega) fun _ => few_step (few_hash _) (by omega) fun _ => few_pure _ _) _) (by omega) fun _ => trivial
  · refine few_step (few_content ..) (by omega) fun _ =>
      few_step (few_each (a := 1) fun _ => few_ite (few_hash _) trivial) (by omega) fun _ =>
      few_step (few_picks g few_stock ..) (by omega) fun _ => few_step (few_each (a := 2) fun m => ?_) (by omega) fun _ => trivial
    dsimp only; split
    exacts [trivial, trivial, trivial, few_step (few_hash _) (by omega) fun _ => few_step (few_hash _) (by omega) fun _ => trivial, trivial]
  · trivial
theorem few_up {p : X (signer ℓ W) α} {n : ℕ} (h : Few p n) : Few (up p) n := few_via h fun _ => few_call _
def calls (ℓ : Line) : ℕ := 65 * 2 ^ ℓ.n + 2 * ℓ.n + 20 * ℓ.K + 31
theorem few_message (off lie) (x : Call ℓ W) (s : State ℓ W) : Few (answer off lie x s) (calls ℓ) := by
  unfold calls
  cases x with
  | ora z => exact (few_map _ (few_call _)).mono (by omega)
  | start p r => exact (few_map _ (few_up (few_check p r))).mono (by dsimp only; omega)
  | link i p r secret other =>
    refine few_step (few_up (few_check p r)) (by dsimp only; omega) fun _ => ?_
    dsimp only; split
    · trivial
    · exact few_step (few_up (few_load ..)) (by dsimp only; omega) fun _ => trivial
  | ask n o => trivial
  | carry n k room =>
    rw [answer]; split
    · split
      · exact few_step (few_up (few_via (few_signer ..) (few_answer _))) (by omega) fun _ =>
          few_step (few_call _) (by omega) fun _ => trivial
      · trivial
    · trivial
  | bring n k =>
    rw [answer]; split
    · split
      · refine few_step (few_call _) (by omega) fun _ => ?_
        split
        · exact few_step (few_up (few_judge ..)) (by omega) fun _ => trivial
        · trivial
      · trivial
    · trivial
  | close n => trivial
  | drop n _ _ => trivial
end Rime.OpenForm.Blame
