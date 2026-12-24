import MoulinHelped.Sealed.OnBytes.Witness.Two.Whole
import MoulinHelped.Sealed.Keys.Witness.KeySome
import MoulinHelped.Witness.Fast.ReadySetup
import Moulin.Proof.Chain.WitLive
/-! # The values of a key generation at 2 of 3 with identifier 0 and wide integers 0 -/
open MoulinMajority MoulinMajority.Check MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Two.Script
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core
variable {β : Type} {t : Task Tri} {j : Sit} {o : OutputShares}
theorem wk_tagList {s : ℕ} {fin : β → ℕ → Prop} (k : Kind t) {n kk of : ℕ} {x : OutputShares → Vals} {sm : Vals} {y : OutputShares → Vals} {name : String}
    {form : Form} {f : Vals → PostCommit Tri β} (e : at' t (passAt t + n) = [.echo name t.partyList t.partyList form []])
    (v : Van (Form.span form) (y o)) (h : ∀ v, Wk (Tight t j o) s fin (f v) (n + 1)) :
    Wk (Tight t j o) s fin ((do pure ((← fitted t.testers (t.degree true) (← listing j t.testers t.testers y (.tag kk of x sm))) 0)) >>= f) n := by
  have te : t.testers = t.parties := by simp [Task.testers, k.new]
  rw [te]
  refine wk_bind (wk_listing ⟨by rw [e]; rfl, list_one (f := .echo _ _ _ _ _) (.inr rfl) e (k.olds j) ?_⟩ fun _ => wk_fitted fun _ => .done (h _))
  show Van (Form.span (form ++ if _ then [] else [])) (if j ∈ t.parties then _ else 0)
  rw [ite_self, if_pos (k.old ▸ mem_univ j), List.append_nil]; exact v
theorem wk_keying (tidy : Van (12, 0) (o .seedCoin)) (rid) : Wk (Tight (.keygen 0) j o) 8 (fun _ _ => True)
    ((fun _ => (none : Option ReadyBatch)) <$> keygenFinish (.keygen 0) j rid 0 0) 0 := by
  have k : Kind (.keygen 0) := .inl rfl
  refine wk_bind ?_
  unfold keygenFinish
  refine .fly ⟨⟨k.dealers_eq ▸ k.all, fun i => ⟨fun u => ?_, fun u => ?_⟩⟩, list_zero rfl⟩ (fun r r' _ e => by
    simp only [PartySteps.bind, e]) fun r _ => ?_
  · have u : 4269 ≤ i := u
    simp [cut, u]
  · have u : 2629 ≤ i := u
    simp [cut, u]
  refine wk_bind (p := openChecked (.keygen 0) j (· .seedCoin)) (wk_listing ?_ fun _ => wk_fitted fun _ => Wk.done ?_)
  · refine ⟨rfl, list_one (f := .echo _ _ _ _ _) (.inr rfl) rfl (k.olds j) ?_⟩
    show Van (Form.span (_ ++ if _ then [] else [])) (if j ∈ (Task.keygen 0).parties then _ else 0)
    rw [ite_self, if_pos (k.old ▸ mem_univ j)]; exact tidy
  refine .ask nofun fun A => .ask nofun fun w => wk_spread k rfl rfl (fun own => ?_) fun v => wk_require (wk_require ?_)
  · exact (van_cat (van_cat (van_cut _ _))).mono (by simp [Form.span, span, Task.groups]) (by simp [Form.span, span, ceilDiv])
  refine wk_bind ?_
  unfold tagTest
  dsimp only
  refine wk_tagList (n := 4) k rfl ?_ fun _ => wk_tagList (n := 5) k rfl ?_ fun _ => wk_tagList (n := 6) k rfl ?_ fun _ =>
    wk_tagList (n := 7) k rfl ?_ fun _ => ?_
  · exact (van_narrow _).mono (by simp [Form.span, span]) (by simp [Form.span, span])
  · exact (van_cat (van_cat (van_zero (0, 0)))).mono (by simp [Form.span, span]) (by simp [Form.span, span])
  · exact (van_narrow _).mono (by simp [Form.span, span]) (by simp [Form.span, span])
  · exact (van_narrow _).mono (by simp [Form.span, span]) (by simp [Form.span, span])
  unfold require; split_ifs
  · exact .done (.store ⟨rfl, list_zero rfl⟩ (fun _ _ _ _ => rfl) fun _ _ => .ask nofun fun _ => .done (.done trivial))
  · exact .fail
end MoulinHelped.ByteMove.Two.Script
namespace MoulinHelped.ByteMove.Two
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Witness MoulinHelped.ByteMove.Two.Script
open MoulinHelped.Fast.Witness (mk0D mk0D_ok)
open MoulinHelped.ByteMove.Two (trio trio_on0 trio_ok)
/-- The values of the run, with the share of each party. -/
def KeyRun (g : Oracles) (T : Table Tri) (B : ℕ → Sit → Message Tri) (key : KeyInfo) (v : Sit → Vals) : Prop := ∃ κ A q, let t : Task Tri := .keygen 0
  let own (j : Sit) := outOf t T 0 B κ j + Pi.single .wideMask 0
  Early' t T 0 B κ ∧ key.committee = 0 ∧
  Late' t g B own (fun j => (fun _ => none) <$> keygenFinish t j 0 0 0) 8 A q ∧ ∀ j, (∀ n < 8, stores (A n j) = []) ∧
    (∃ sh, stores (A 8 j) = [(key, sh)] ∧ sh (own j) = v j) ∧ ∃ m k, q 8 j = .send m k ∧ m.body (own j) = B 31 j
def firstOnly (n : ℕ) : Broadcast trio := if n = 0 then { nonces := fun j => .inl (numbered (Task.keygen 0 : Task trio) 0 j) } else {}
theorem keyRun (g : Oracles) (hA : ∀ rho c j k, g (Box.Ora.a rho) c j k = 0) :
    ∃ (T : _) (B : _) (key : KeyInfo) (c : ℕ → Vals), KeyRun g T B key (fun j => curve 1 c (Tri.point j)) ∧ key.t = 0 := by
  have k : Kind (.keygen 0) := .inl rfl
  have every : (Task.keygen 0 : Task Tri).parties = univ := trio_on0
  obtain ⟨T, δ, N, κ, key, own, cy, he, hu, -, calm, home, hT0, hst, -, hc⟩ := Sealed.Keys.Seen.key_some trio_ok rfl (.keygen 0) rfl mk0D_ok (by rw [every]; decide) firstOnly
    (fun j _ => ⟨rfl, fun j' i h => by
      cases h
      rw [numbered, zero_add, ← length_sort (· ≤ ·)]
      exact List.idxOf_lt_length_iff.2 ((mem_sort _).2 (every ▸ mem_univ j'))⟩) rfl g hA
  have mem (j : Sit) : j ∈ (Task.keygen 0 : Task Tri).parties := every ▸ mem_univ j
  have done (j : Sit) := he.done j (mem j)
  rw [every] at calm hst hc
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := he.long; omega⟩
  have sid : ((D (.keygen 0) T δ firstOnly (n + 1)).reply 1).sid = 0 := by
    have := L_head (.keygen 0) T δ firstOnly n
    simp only [D, Transcript.reply, List.reverse_reverse, Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, this]; rfl
  set q₀ := keyQ (.keygen 0) (D (.keygen 0) T δ firstOnly (n + 1)) with hq
  have eq : q₀ = fun j => (fun _ => none) <$> keygenFinish (.keygen 0) j 0 0 0 := funext fun j => by rw [hq, keyQ, sid]
  let B := wholeB (.keygen 0) (earlyB (.keygen 0) T δ firstOnly) (lateB g (.keygen 0) own q₀)
  have b1 : B 1 = earlyB (.keygen 0) T δ firstOnly 1 := whole_early 1 (by decide)
  have d0 : dithOf (.keygen 0 : Task Tri) δ = 0 := by funext j; simp [dithOf, Task.attempts]
  obtain ⟨-, early⟩ := early_of k (B := B) (κ := fun _ => κ) he.dith he.calm done ⟨rfl, .inl rfl⟩ whole_early
  have eo : (fun j => outOf (.keygen 0) (plainOf T) 0 B (fun _ => κ) j + Pi.single .wideMask 0) = own := funext fun j => by
    rw [← d0, out_eq (κ := fun _ => κ) k b1 (done j), Pi.single_zero, add_zero, hu j (mem j)]
  have w (j) : Wk (Tight (.keygen 0) j (own j)) 8 (fun _ _ => True) (q₀ j) 0 := wk_keying (by
    obtain ⟨_, _, -, u, -⟩ := fol_done (member_shape k.ok (by rw [k.old]; exact mem_union_left _ (mem_univ j))) (done j)
    rw [hu j (mem j), Pi.add_apply, Pi.single_eq_of_ne (show Output.seedCoin ≠ .pad from nofun), add_zero]; exact van_of_cut (u _)) _
  have st (j) : ∃ sh m f, stores (lateAt g (.keygen 0) univ own q₀ 8 j).1 = [(key, sh)] ∧ lq g (.keygen 0) univ own q₀ 8 j = .send m f ∧
      sh = shareOf (firstLate g (.keygen 0) univ own (D (.keygen 0) T δ firstOnly (n + 1))) := by
    have mem' : (key, _) ∈ stores (lateAt g (.keygen 0) univ own q₀ 8 j).1 := List.mem_filterMap.2 ⟨_, hst j, rfl⟩
    rcases (walk_at calm (w j) 8 (by decide)).2 with e | ⟨-, x, m, f, e, e'⟩ <;> rw [e] at mem'
    · cases mem'
    · exact ⟨_, m, f, by rw [e, ← List.mem_singleton.1 mem'], e', rfl⟩
  refine ⟨plainOf T, B, key, cy, ⟨fun _ => κ, fun n j => (lateAt g (.keygen 0) univ own q₀ n j).1,
    lq g (.keygen 0) univ own q₀, d0 ▸ early, home, ?_, fun j => ⟨fun n u => ?_, ?_⟩⟩, hT0⟩
  · rw [eo, ← eq]; exact late_of k calm (by decide) w whole_late
  · exact (walk_at calm (w j) n (by omega)).2.resolve_right fun c => by omega
  · obtain ⟨sh, m, f, a, b, c⟩ := st j
    rw [eo]
    refine ⟨⟨sh, a, by rw [c]; exact hc j (mem_univ j)⟩, m, f, b, ?_⟩
    rw [show B 31 = _ from whole_late (t := .keygen 0) 8]; simp only [lateB, b]
end MoulinHelped.ByteMove.Two
