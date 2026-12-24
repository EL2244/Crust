import Rime.Estimates.Repair.Proof.Costs.KeyServe
import Rime.Estimates.Repair.Proof.MoveCount
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
variable {G : Setting} {T : Signer G} {cost : T.Req → ℕ} {α β : Type} {wd : ℕ}
def moved (wd : ℕ) (cost : T.Req → ℕ) : Still.Call T ⊕ Moves.Spot G → ℕ := Sum.elim (still wd cost) fun _ => 1
section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {ω : Q → ℕ} {ω' : Q' → ℕ}
theorem weighs_serve' {p : Prog Q R α} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {n : ℕ} (v : Weighs ω p n)
    (u : ∀ x t, Weighs ω' (h x t) (ω x)) (t : σ) : Weighs ω' (p.serve h t) n := by
  induction p generalizing n t with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (v b hb) t
  | ask x f ih => exact ((u x t).bind fun y => ih y.1 (v.2 y.1) y.2).mono (by have := v.1; omega)
theorem weighs_ite {c : Prop} [Decidable c] {p q : Prog Q R α} {n : ℕ} (h : c → Weighs ω p n) (h' : ¬ c → Weighs ω q n) :
    Weighs ω (if c then p else q) n := by split_ifs with i; exacts [h i, h' i]
theorem weighs_pure (a : α) {n : ℕ} : Weighs ω (pure a : Prog Q R α) n := trivial
theorem weighs_elim {γ : Type} {o : Option γ} {p : Prog Q R α} {f : γ → Prog Q R α} {n : ℕ} (hp : Weighs ω p n)
    (hf : ∀ a, Weighs ω (f a) n) : Weighs ω (o.elim p f) n := by cases o; exacts [hp, hf _]
theorem weighs_then {p : Prog Q R α} {f : α → Prog Q R β} {n m N : ℕ} (h : Weighs ω p n) (h' : ∀ a, Weighs ω (f a) m)
    (l : n + m ≤ N) : Weighs ω (p >>= f) N := (Weighs.bind h h').mono l
theorem weighs_mapM {γ : Type} {l : List γ} {f : γ → Prog Q R α} {n : ℕ} (h : ∀ a ∈ l, Weighs ω (f a) n) :
    Weighs ω (l.mapM f) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact weighs_then (h a (.head _)) (fun _ => weighs_then (ih fun b hb => h b (.tail _ hb)) (fun _ => trivial) (Nat.add_zero _).le)
      (by simp [Nat.succ_mul]; omega)
end
section
variable (one : 1 ≤ wd)
include one
theorem weighs_side (z : Moves.Spot G) : Weighs (moved (T := T) wd cost) (Moves.side z) wd := weighs_call _ one
theorem weighs_below (y : Still.Call T) : Weighs (moved (T := T) wd cost) (Moves.below y) (still wd cost y) :=
  weighs_call _ le_rfl
theorem weighs_hash (x : Point G) : Weighs (moved (T := T) wd cost) (Moves.hash x) wd := weighs_call _ le_rfl
theorem weighs_route (h : Home G) (z : Ora T) : Weighs (moved (T := T) wd cost) (Moves.route h z) wd := by
  unfold Moves.route; split <;> first | exact weighs_side one _ | exact weighs_call _ le_rfl
theorem weighs_text (h : Home G) {p : Y T α} {n : ℕ} (hp : Still.Keygen.CostO p n) : Weighs (moved (T := T) wd cost) (Moves.text h p) (wd * n) :=
  Weighs.via (weighs_of_calls (k := wd) hp fun _ => le_rfl) fun z => weighs_route one h z
theorem weighs_checked (lv : ℕ) (s : Moves.Over G) (r : RecoveryData G) (no : β) {f : Dig → Moves.Over G → Moves.Mid T (β × Moves.Over G)} {K : ℕ}
    (hf : ∀ gid s', Weighs (moved wd cost) (f gid s') K) : Weighs (moved wd cost) (Moves.checked lv s r no f) (wd * (G.n + 4) + K) := by
  unfold Moves.checked
  refine Weighs.bind ?_ fun o => ?_
  · cases s.params with
    | none => trivial
    | some p => exact weighs_text one _ (Moves.Count.cost_check' p r)
  · split
    · split
      · trivial
      · exact hf _ _
    · trivial
theorem weighs_pairOf (k : ℕ) (gid : Dig) (q : Party G) : Weighs (moved (T := T) wd cost) (Moves.pairOf k gid q) wd :=
  Weighs.map _ (weighs_side one _)
end
def dear (wd : ℕ) (cost : T.Req → ℕ) (y : Still.Call T ⊕ Moves.Spot G) : Bool := decide (wd < moved wd cost y)
section
variable (one : 1 ≤ wd) (lv : ℕ) (s : Moves.Over G)
include one
theorem weighs_recover (i : Party G) (r : RecoveryData G) :
    Weighs (moved (T := T) wd cost) (Moves.act lv (.recover i r) s) (wd * (G.n + 4) + (70 * G.width + 23) * wd) := by
  dsimp only [Moves.act]
  exact weighs_ite (fun _ => weighs_checked one lv s r _ fun gid s' => Weighs.map _ (weighs_below one _)) fun _ => trivial
theorem weighs_away (i : Party G) (x : Away G) : Weighs (moved (T := T) wd cost) (Moves.act lv (.away i x) s) (7 * wd) :=
  Weighs.map _ (weighs_below one _)
theorem weighs_start (i : Party G) : Weighs (moved (T := T) wd cost) (Moves.act lv (.start i) s) (keyed G) :=
  Weighs.map _ (weighs_below one _)
theorem weighs_move_step (m : ℕ) (x : Reply G) : Weighs (moved (T := T) wd cost) (Moves.act lv (.step m x) s) (keyed G) :=
  Weighs.map _ (weighs_below one _)
theorem weighs_name (p : Description G) : Weighs (moved (T := T) wd cost) (Moves.act lv (.name p) s) 0 := by
  dsimp only [Moves.act]; exact weighs_ite (fun _ => Weighs.map _ (weighs_below one _)) fun _ => trivial
theorem weighs_publish (k : ℕ) (r : RecoveryData G) (q : Party G) :
    Weighs (moved (T := T) wd cost) (Moves.act lv (.publish k r q) s) (wd * (G.n + 4) + wd) := by
  dsimp only [Moves.act]
  refine weighs_ite (fun _ => weighs_checked one lv s r _ fun gid s' => ?_) fun _ => trivial
  cases addPair s'.pairs (k, gid, q) with
  | none => trivial
  | some l => exact Weighs.map _ (weighs_pairOf one ..)
theorem weighs_bare (k : ℕ) (x : Bare) : Weighs (moved (T := T) wd cost) (Moves.act lv (.bare k x) s) (wd * 1) := by
  dsimp only [Moves.act]
  exact Weighs.map _ (weighs_ite (fun _ => weighs_text one _ (Moves.Count.cost_bare ..)) fun _ => trivial)
theorem dear_side (z : Moves.Spot G) : dear wd cost (.inr z : Still.Call T ⊕ Moves.Spot G) = false := by
  simp only [dear, moved, Sum.elim_inr]; simp; omega
theorem dear_ora (z : Ora T) : dear wd cost (.inl (.ora z) : Still.Call T ⊕ Moves.Spot G) = false := by
  simp [dear, moved, still]
theorem dearMarks : Moves.Count.Marks (dear (T := T) wd cost) 0 0 1 1 1 0 where
  side z := by rw [dear_side one]; rfl
  hash x := by rw [dear_ora one]; rfl
  check hm p r := Moves.Count.text_none (dear_ora one) (dear_side one) ..
  stream hm gid q key j ct := Moves.Count.text_none (dear_ora one) (dear_side one) ..
  gid hm w := Moves.Count.text_none (dear_ora one) (dear_side one) ..
  bare hm k x := Moves.Count.text_none (dear_ora one) (dear_side one) ..
  light x _ := Bool.toNat_le _
  loads x _ := Bool.toNat_le _
  adopt r q l := Bool.toNat_le _
  spare n o q := by simp [dear, moved, still]
theorem weighs_cheap {p : Moves.Mid T α} {n : ℕ} (hc : Law.Calls (fun _ => true) p n) (hd : Law.Calls (dear wd cost) p 0) :
    Weighs (moved wd cost) p (wd * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (hc b hb) (hd b hb)
  | ask x f ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hc.1)
    have c : dear wd cost x = false := by simpa using hd.1
    have w : moved wd cost x ≤ wd := by simpa [dear] using c
    exact ⟨by rw [Nat.mul_add]; omega, fun r => (ih r (by simpa using hc.2 r) (by simpa [c] using hd.2 r)).mono
      (by rw [Nat.mul_add]; omega)⟩
theorem weighs_give (n : ℕ) (q : Party G) (ek : G.W.kem.EK) :
    Weighs (moved (T := T) wd cost) (Moves.act lv (.give n q ek) s) (wd * 7) := by
  refine weighs_cheap one ?_ ?_
  · exact Law.calls_mono (by
      dsimp only [Moves.act]
      split
      · split
        · split
          · exact Moves.Count.calls_give Moves.Count.marks_all lv _ ..
          · exact calls_pure _
        · exact Moves.Count.calls_give Moves.Count.marks_all lv _ ..
      · exact calls_pure _) (by omega)
  · dsimp only [Moves.act]
    split
    · split
      · split
        · exact Law.calls_mono (Moves.Count.calls_give (dearMarks one) lv _ ..) (by omega)
        · exact calls_pure _
      · exact Law.calls_mono (Moves.Count.calls_give (dearMarks one) lv _ ..) (by omega)
    · exact calls_pure _
theorem weighs_other (h : Home G) (w : Abroad G) (x : Work G) :
    Weighs (moved (T := T) wd cost) (Moves.act lv (.other h w x) s) (wd * 4) := by
  refine weighs_cheap one ?_ ?_
  · dsimp only [Moves.act]
    refine Law.calls_mono (n := 1 * 2 + (1 + 1)) ?_ (by omega)
    exact calls_ite (calls_add (Moves.Count.marks_all.gid h w) fun g =>
      calls_ite (calls_pure _) (Moves.Count.calls_labour Moves.Count.marks_all lv _ ..)) (calls_pure _)
  · dsimp only [Moves.act]
    refine Law.calls_mono (n := 0 * 2 + (0 + 0)) ?_ (by omega)
    exact calls_ite (calls_add ((dearMarks one).gid h w) fun g =>
      calls_ite (calls_pure _) (Moves.Count.calls_labour (dearMarks one) lv _ ..)) (calls_pure _)
theorem weighs_unshut (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) :
    Weighs (moved (T := T) wd cost) (Moves.unshut lv s k gid j b tail) (wd * 2) :=
  weighs_cheap one (Law.calls_mono (Moves.Count.calls_unshut Moves.Count.marks_all lv s ..) (by omega))
    (Law.calls_mono (Moves.Count.calls_unshut (dearMarks one) lv s ..) (by omega))
theorem weighs_adopt_held (r : RecoveryData G) (q : Party G) (l : List (Still.Offer G)) (hl : l.length ≤ (held q).length) :
    Weighs (moved (T := T) wd cost) (Moves.below (.adopt r q l)) ((G.width + 68 * G.width + 11) * wd) :=
  (weighs_below one _).mono (Nat.mul_le_mul_right _ (by
    have := Still.Keygen.len_held (G := G) q; have := min_le_left l.length (G.n * G.width); omega))
theorem weighs_reload (k : ℕ) (r : RecoveryData G) (q : Party G) (b : Box) :
    Weighs (moved (T := T) wd cost) (Moves.act lv (.reload k r q b) s)
      (wd * (G.n + 4) + (2 * wd + (G.width + 68 * G.width + 11) * wd)) := by
  dsimp only [Moves.act]
  refine weighs_ite (fun _ => weighs_checked one lv s r _ fun gid s' => ?_) fun _ => trivial
  refine weighs_ite (fun _ => trivial) fun _ => weighs_ite (fun _ => ?_) fun _ => ?_
  · exact weighs_elim trivial fun o => Weighs.map _ ((weighs_adopt_held one r q _ (by simp)).mono (by omega))
  · refine weighs_then (n := wd * 2) (m := (G.width + 68 * G.width + 11) * wd) (weighs_unshut one lv _ ..) (fun u => ?_) (by omega)
    exact weighs_elim trivial fun x => Weighs.map _ (weighs_adopt_held one r q _ (by simp [List.length_zip]))
theorem weighs_streamOf3 (h3 : 3 ≤ lv) (o : Moves.Sent G) (j : Party G) : Weighs (moved (T := T) wd cost) (Moves.streamOf lv o j) (wd * 2) := by
  unfold Moves.streamOf
  split
  · exact (weighs_side one _).mono (by omega)
  · refine weighs_then (n := wd) (m := wd) ?_ (fun _ => weighs_hash one _) (by omega)
    first
      | exact weighs_side one _
      | (split
         · exact weighs_side one _
         · omega)
theorem weighs_offers3 (h3 : 3 ≤ lv) (k : ℕ) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (b : Party G × Parcel G) :
    Weighs (moved (T := T) wd cost) (Moves.offers lv s k gid q dk b) (wd * 2) := by
  unfold Moves.offers
  dsimp only
  split
  · exact weighs_ite (fun _ => Weighs.map _ ((weighs_side one _).mono (by omega))) fun _ => Weighs.map _ (weighs_streamOf3 one lv h3 ..)
  · exact Weighs.map _ (Weighs.map _ (weighs_text one _ (Moves.Count.cost_stream ..)))
theorem weighs_take (h3 : 3 ≤ lv) (k : ℕ) (r : RecoveryData G) (q : Party G) (l : List (Party G × Parcel G)) :
    Weighs (moved (T := T) wd cost) (Moves.act lv (.take k r q l) s)
      (wd * (G.n + 4) + (wd + (wd * (G.n * 2) + ((G.n * G.width + 68 * G.width + 11) * wd + wd * 3)))) := by
  dsimp only [Moves.act]
  refine weighs_ite (fun _ => weighs_checked one lv s r _ fun gid s' => ?_) fun _ => trivial
  split
  · rename_i c hc
    have hl : l.length ≤ G.n := by split_ifs at hc with h; exact h.1
    refine weighs_then (weighs_pairOf one ..) (fun e => ?_) le_rfl
    refine weighs_then (n := wd * (G.n * 2)) ?_ (fun x => ?_) le_rfl
    · exact (weighs_mapM (fun b _ => weighs_offers3 one lv _ h3 ..)).mono (by
        have := (List.length_filter_le (fun b : Party G × Parcel G => decide (b.2.2.length = (common b.1 q).length)) l).trans hl
        nlinarith)
    refine weighs_then ((weighs_below one _).mono (Nat.mul_le_mul_right _ ?_)) (fun y => ?_) le_rfl
    · have := min_le_right x.flatten.length (G.n * G.width); omega
    · exact weighs_ite (fun _ => Weighs.map _ (weighs_cheap one (Law.calls_mono (Moves.Count.calls_cover Moves.Count.marks_all lv _ ..) (by omega))
        (Law.calls_mono (Moves.Count.calls_cover (dearMarks one) lv _ ..) (by omega)))) fun _ => trivial
  · trivial
end
end Rime.Estimates.Repair.Costs
