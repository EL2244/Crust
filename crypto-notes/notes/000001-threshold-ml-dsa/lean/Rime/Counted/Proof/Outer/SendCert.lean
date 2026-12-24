import Cost.Proof.StepPick
import Rime.Counted.Proof.Outer.Send
import Rime.Counted.Proof.Plan
open Cost Rime.Model
noncomputable section
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Outer
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans)
open Cost.Data (code)
open Rime.Counted.Library.Programs (atop port tuple)
open scoped ENNReal
open Rime.Model (Links seen)
variable {x : Caps} {E : Library} {δ : ℝ≥0∞} {φ : Fees} {θ : Ghost x} {v w t : Val} {j : ℕ} {s : Links}

def shown : _root_.Cost.Rep (Option (Model.Message x.ρ x.W)) := fun r w => sized (2 ^ 23 - 2 ^ 16) r w ∧ match r with
  | some (.two (_, m)) | some (.certification _ _ (_, m)) => m.1.1.1.length + m.1.1.2.length ≤ 128 ∧ m.2 = none | _ => True
abbrev seenCode : Code := pick (.comp .fst .snd) [.num 0, .id, .id, .pair (.num 1) (.pair (.num 3)
  (.pair (.comp .fst (.comp .snd .snd)) (.comp .fst (.comp .snd (.comp .snd .snd))))), .id, .id, .num 0] 0
theorem seen_ev {o : Option (Message x.G)} (h : maybe message o w) : Ev E w (o.bind seen) shown seenCode 160 := by
  cases o with
  | none =>
    obtain rfl : w = num 0 := h
    exact (Ev.pick (k := 0) rfl rfl (Ev.by (n := 1) rfl ⟨⟨rfl, by decide⟩, trivial⟩)).le (by decide)
  | some m =>
    obtain ⟨rfl, hs⟩ := sized_maybe (o := some m) (b := 2 ^ 21) ⟨h.1, h.2.1⟩
    have hm := h.2.2
    cases m with
    | one e => exact (Ev.pick (k := 1) rfl rfl (Ev.by (n := 1) rfl ⟨⟨rfl, hs.trans (by norm_num)⟩, trivial⟩)).le (by decide)
    | two e => exact (Ev.pick (k := 2) rfl rfl (Ev.by (n := 1) rfl ⟨⟨rfl, hs.trans (by norm_num)⟩, hm⟩)).le (by decide)
    | three e l y =>
      refine (Ev.pick (k := 3) rfl rfl (Ev.by (n := 20) rfl ⟨⟨rfl, le_trans ?_ (hs.trans (by norm_num))⟩, trivial⟩)).le (by decide)
      change (_root_.Cost.Data.code (1, 3, e, l)).size ≤ (_root_.Cost.Data.code (1, 3, e, l, y)).size
      simp only [size_pair]; omega
    | four e => exact (Ev.pick (k := 4) rfl rfl (Ev.by (n := 1) rfl ⟨⟨rfl, hs.trans (by norm_num)⟩, trivial⟩)).le (by decide)
    | certification a b c => exact (Ev.pick (k := 5) rfl rfl (Ev.by (n := 1) rfl ⟨⟨rfl, hs.trans (by norm_num)⟩, hm⟩)).le (by decide)
    | failed a b c => exact (Ev.pick (k := 6) rfl rfl (Ev.by (n := 1) rfl ⟨⟨rfl, by decide⟩, trivial⟩)).le (by decide)
abbrev retagged (k : ℕ) : Code := .comp .ask (.pair (.num k) body')
def sendMoves : List Code := [
  .ite (.ite (ap .sub (.num 256) (ap .shr (span (.comp .fst (.comp .fst body'))) (.num 3))) (.num 1) (.num 0))
    (andKeep (retagged 1) (.num 0)) (.pair (.num 0) .snd),
  andKeep (retagged 2) seenCode, andKeep (retagged 3) seenCode, andKeep (retagged 4) .fst,
  .comp (.comp (.pair .snd (.comp .snd (.comp .fst .fst))) (.pair .id (.comp .ask (.pair (.num 6) (.pair (.comp .fst (.comp body' .fst))
    (.pair (.comp .snd (.comp body' .fst)) .snd)))))) (.pair .id (bytes_fixed 32).code),
  pick (.comp .fst atY) [.comp fresh_made.code (.pair atM .snd), commit_made.code, reveal_made.code, sign_made.code] 0]
def sendReduction : Reduction where
  first := .pair .id (.num 0)
  ans := .id
  host := pick (.comp .fst (.comp .snd .fst)) sendMoves 0
  last := .comp (.pair .fst (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .snd))
    (.pair (.comp .snd (.comp .snd .snd)) (.comp .snd (.comp .snd .snd)))))) .fst
def Relays (E : Library) (δ : ℝ≥0∞) (θ : Ghost x) (φ : Fees) (y : Move x.ρ x.W) : Prop := ∀ j v s t, j < 2 ^ 290 → φ.β < 2 ^ 257 →
  moveCall θ φ y v → links j s t → _root_.Cost.Ex E δ (atop E (callPort θ φ)) (pair (pair (num 1) v) t) ((send x).host (.inr y) s)
    (_root_.Cost.both (moveReply y) (links (j + 1))) sendReduction.host (10 * φ.β + 2 * φ.req + 6300)
theorem shown_deliver {m r o} (h : shown o w) : moveReply (x := x) (.deliver m r) o w := by
  refine ⟨h.1, ?_⟩
  have := h.2
  rcases o with _ | _ | _ | _ | _ | _ <;> exact this
theorem host_pick {α : Type} {J : Port (Rime.Call x.T ⊕ _root_.Empty) (Two Rime.Call.Reply Nothing)} {p : Sending x α} {r : _root_.Cost.Rep α} {c : Code} {n m : ℕ}
    (k : ℕ) (u : Val) (hc : sendMoves[k]? = some c) (h : _root_.Cost.Ex E δ J (pair (pair (num 1) (pair (num k) u)) t) p r c n)
    (hn : n + (k + 1) * (5 + 3 * k.size + 6) ≤ m) : _root_.Cost.Ex E δ J (pair (pair (num 1) (pair (num k) u)) t) p r sendReduction.host m :=
  (Ex.pick (m := 5) rfl hc h).mono (fun _ _ => id) hn
theorem ex_retag {z : Rime.Call x.T} {k k' : ℕ} {u : Val} (h : (callPort θ φ).call z (.inl (pair (num k) u))) (hk : k < 8)
    (hs : u.size ≤ φ.β) : _root_.Cost.Ex E δ (atop E (callPort θ φ)) (pair (pair (num 1) (pair (num k') u)) t)
      (.ask (.inl z) .ret : Sending x z.Reply) ((callPort θ φ).reply z) (retagged k) (φ.β + φ.req + 86) := by
  have := Nat.size_le.2 (show k < 2 ^ 3 from hk)
  refine Ex.mono (ex_down (a := ()) (s := φ.β + 5) (n := 10) (r := fun _ w => w = pair (num k) u) (Ev.by rfl rfl (by omega)) ?_)
    (fun _ _ => id) (by simp only [callPort, port]; omega)
  rintro _ rfl
  exact ⟨h, by simp only [Val.size]; omega⟩
theorem relays_name (p) : Relays E δ θ φ (.name p) := by
  intro j v s t hj hβ hy hs
  have up : links (j + 1) s t := links_of hs
  obtain ⟨u, rfl, rfl, hb⟩ := hy
  have hl : sized φ.β p.name (_root_.Cost.Data.code p.name) := ⟨rfl, (le_pair hb).1⟩
  let u := pair (_root_.Cost.Data.code (real θ p)) (pair (_root_.Cost.Data.code (Keyed θ p)) (num 0))
  have := Var.by (v := pair (pair (num 1) (pair (num 0) u)) t) (c := .comp .fst (.comp .fst body')) (fun _ => rfl) hl
  have test : Ev E (pair (pair (num 1) (pair (num 0) u)) t) (p.name.length < 256) (sized 2) _ _ := inferInstance
  have h256 : wd 256 = 10 := by rw [wd_eq]; decide
  have := wd_le hβ
  refine host_pick 0 u rfl (n := 2 * φ.β + φ.req + 1000) ?_ (by norm_num; omega)
  simp only [send, relay]
  by_cases hp : p.name.length < 256
  · rw [dif_pos hp]
    refine Ex.mono (ex_yes test hp (ex_map (ex_down (U := callPort θ φ) (z := .name p) (a := ()) (s := φ.β + 8) (n := 8)
      (r := fun _ w => w = pair (num 1) u) (Ev.by rfl rfl) ?_) fun _ w _ =>
        ev_keep (Ev.by (n := 1) rfl ⟨⟨rfl, by decide⟩, trivial⟩) up)) (fun _ _ => id) ?_
    · rintro _ rfl
      have := Small.out (Keyed θ p)
      exact ⟨⟨_, rfl, ⟨_, rfl, ⟨rfl, hb⟩, hp⟩, not_marked⟩, by simp only [u, Val.size, Nat.size_one, Nat.size_zero]; omega⟩
    · simp only [callPort, port]; omega
  · rw [dif_neg hp]
    exact Ex.mono (ex_no test hp (n' := 3) (Ex.pure (h := Ev.by (w := pair (num 0) t) rfl ⟨⟨⟨rfl, show 1 ≤ _ by norm_num⟩, trivial⟩, up⟩))) (fun _ _ => id) (by omega)
theorem relays_start (i) : Relays E δ θ φ (.start i) := by
  rintro j v s t hj hβ ⟨rfl, hb⟩ hs
  refine host_pick 1 (_root_.Cost.Data.code i) rfl (n := φ.β + φ.req + 86 + (160 + 6) + 3) ?_ (by simp only [size_small]; omega)
  exact ex_map (n' := 160 + 6) (ex_retag (z := .start i) (k := 2) ⟨_, rfl, rfl, not_marked⟩ (by decide) (le_pair hb).2) fun _ w h =>
    ev_keep (n := 160) ((seen_ev h).mono (fun _ g => ⟨g.1, trivial⟩) le_rfl) (links_of hs)
theorem relays_deliver (m r) : Relays E δ θ φ (.deliver m r) := by
  rintro j v s t hj hβ ⟨rfl, hb⟩ hs
  have hb' : (pair (num 3) (_root_.Cost.Data.code (m, r))).size ≤ φ.β := by
    change (pair (num 2) (_root_.Cost.Data.code (m, r))).size ≤ _ at hb; simp only [Val.size, size_small] at *; omega
  refine host_pick 2 (_root_.Cost.Data.code (m, r)) rfl (n := φ.β + φ.req + 86 + (160 + 6) + 3) ?_ (by simp only [size_small]; omega)
  exact ex_map (n' := 160 + 6) (ex_retag (z := .step m r) (k := 3) ⟨_, rfl, ⟨rfl, hb'⟩, not_marked⟩ (by decide) (le_pair hb').2) fun _ w h =>
    ev_keep (n := 160) ((seen_ev h).mono (fun _ => shown_deliver) le_rfl) (links_of hs)
theorem relays_recover (i r) : Relays E δ θ φ (.recover i r) := by
  rintro j v s t hj hβ ⟨rfl, hb⟩ hs
  have hb' : (pair (num 4) (_root_.Cost.Data.code (i, r))).size ≤ φ.β + 1 := by
    change (pair (num 3) (_root_.Cost.Data.code (i, r))).size ≤ _ at hb; simp only [Val.size, size_small] at *; omega
  refine host_pick 3 (_root_.Cost.Data.code (i, r)) rfl (n := φ.β + φ.req + 86 + (1 + 6) + 3) ?_ (by simp only [size_small]; omega)
  refine ex_map (n' := 1 + 6) (ex_retag (z := .recover i r) (k := 4) ⟨_, rfl, ⟨rfl, hb'⟩, not_marked⟩ (by decide) (le_pair hb).2)
    fun o w h => ev_keep (n := 1) (Ev.by rfl ⟨?_, trivial⟩ le_rfl) (links_of hs)
  obtain ⟨rfl, -⟩ := h
  exact ⟨rfl, (Small.out (α := Bool) o.1).trans (by norm_num)⟩
theorem relays_ack [Flips E] (i d) : Relays E δ θ φ (.ack i d) := by
  rintro j v s t hj hβ ⟨rfl, hb⟩ hs
  have up : links (j + 1) s t := links_of hs
  have h32 : wd 32 = 7 := by rw [wd_eq]; decide
  refine host_pick 4 (pair (_root_.Cost.Data.code i) (_root_.Cost.Data.code d)) rfl (n := 40 * 32 + 8 * wd 32 + 64 + (30 + (φ.β + 260) + φ.req + 71 + 7 + 3) + 3) ?_
    (by simp only [size_small]; omega)
  refine ex_bind (n' := 30 + (φ.β + 260) + φ.req + 71 + 7 + 3) ((bytes_fixed 32).spec E δ _ _ _ _) fun rnd u hu => ?_
  refine ex_map (n' := 7) (ex_down (U := callPort θ φ) (z := .away i (.ack d rnd)) (a := ()) (n := 30) (s := φ.β + 260)
    (r := fun _ w => w = pair (num 6) (pair (_root_.Cost.Data.code i) (pair (_root_.Cost.Data.code d) u))) (Ev.by rfl rfl) ?_) fun o w h => ?_
  · rintro _ rfl
    obtain ⟨rfl, hu⟩ := hu
    change (pair (num 4) (pair (_root_.Cost.Data.code i) (_root_.Cost.Data.code d))).size ≤ _ at hb
    exact ⟨⟨_, rfl, rfl, not_marked⟩, by simp only [Val.size, size_small] at *; omega⟩
  · refine Ev.by rfl ⟨⟨sized_le (by norm_num) h.1, ?_⟩, up⟩ le_rfl
    cases o with
    | none => trivial
    | some m => exact h.2 m rfl
theorem ask_pick {α : Type} {J : Port (Rime.Call x.T ⊕ _root_.Empty) (Two Rime.Call.Reply Nothing)} {p : Sending x α} {r : _root_.Cost.Rep α} {c : Code} {n : ℕ}
    {cs : List Code} (k : ℕ) {m : ℕ} {y : Req x} (e : (_root_.Cost.Data.code y).fst = num k) (hc : cs[k]? = some c) (h : _root_.Cost.Ex E δ J (asked m y t) p r c n)
    (hk : k < 4 := by decide) : _root_.Cost.Ex E δ J (asked m y t) p r (pick (.comp .fst atY) cs 0) (n + 84) := by
  have := Nat.size_le.2 (show k < 2 ^ 2 from hk)
  refine (Ex.pick (m := 9) (by rw [← e]; rfl) hc h).mono (fun _ _ => id) ?_
  have := Nat.mul_le_mul (show k + 1 ≤ 4 from hk) (show 9 + 3 * k.size + 6 ≤ 21 by omega)
  omega
theorem relays_request (m y) : Relays E δ θ φ (.request m y) := by
  rintro j v s t hj hβ ⟨rfl, hb⟩ hs
  refine host_pick 5 (_root_.Cost.Data.code (m, y)) rfl (n := 10 * φ.β + 2 * φ.req + 6084) ?_ (by simp only [size_small]; omega)
  obtain ⟨h1, -, h3⟩ := part_le hb
  cases y with
  | offer =>
    have := Fact.mk hj; have := Fact.mk h3
    rw [host_offer]
    have e : Ev E (asked m (.offer : Req x) t) (m, s.next, s.offered, s.committed, s.revealed) (inParts φ.β j j j j) (.pair atM .snd) 9 :=
      Ev.by (w := pair (_root_.Cost.Data.code m) t) rfl ⟨h1, hs⟩
    exact Ex.mono (ask_pick 0 rfl rfl (Ex.from e fun w e => fresh_made.spec x E δ φ θ j _ _ _ _ w e))
      (fun _ _ g => ⟨⟨sized_le (by norm_num) (sized_maybe g.1), trivial⟩, links_of g.2⟩) (by omega)
  | commit hd salt =>
    rw [host_commit]
    exact Ex.mono (ask_pick 1 rfl rfl (commit_made.spec x E δ φ θ j m hd salt s t hj hs hb)) (fun _ _ g => ⟨⟨g.1, trivial⟩, g.2⟩) (by omega)
  | reveal hd S cms sum ctx msg =>
    rw [host_reveal]
    exact Ex.mono (ask_pick 2 rfl rfl (reveal_made.spec x E δ φ θ j m hd _ s t hj hs hb rfl)) (fun _ _ g => ⟨⟨g.1, trivial⟩, g.2⟩) (by omega)
  | sign hd sd =>
    rw [host_sign]
    exact Ex.mono (ask_pick 3 rfl rfl (sign_made.spec x E δ φ θ j m hd _ s t hj hs hb rfl)) (fun _ _ g => ⟨⟨g.1, trivial⟩, g.2⟩) (by omega)
theorem relays [Flips E] : ∀ y, Relays E δ θ φ y
  | .name _ => relays_name _ | .start _ => relays_start _ | .deliver .. => relays_deliver _ _ | .recover .. => relays_recover _ _
  | .ack .. => relays_ack _ _ | .request .. => relays_request _ _
theorem send_cert (x : Caps) : SendCert x 3000 { a := 6300, β := 10, req := 2 } { a := 32 } := by
  refine ⟨sendReduction, ?_, fun E φ L δ _ N u hN => ⟨fun j _ => links j, fun θ r => ⟨fun i w hw => ?_, ?_, ?_, ?_⟩⟩⟩
  · have a := Sized.out (c := sendReduction.host) (self := by unfold sendReduction sendMoves; infer_instance)
    refine (Nat.add_le_add_right (Nat.add_le_add_left a _) _).trans ?_
    simp only [wd_eq]; decide +kernel
  · exact .ret ⟨hw, 0, ⟨⟨rfl, le_rfl⟩, fun _ => get_zero _, fun _ => get_zero _, fun _ => get_zero _⟩, show 3 ≤ 16 by decide⟩
  · rintro j - (z | y) v s t k h hc
    · exact hc.elim
    · cases h
  · rintro j hj (z | y) v s t k h hc hs
    · exact hc.elim
    obtain ⟨u, e, hy⟩ := hc
    obtain rfl := Sum.inl.inj e
    refine (relays y j _ s t (hj.trans hN) L.long.2 hy hs).out.mono fun a z g ⟨h1, h2⟩ => ⟨h1.1, 0, h1.2, ?_⟩
    simp only [movePort, Price.at]; omega
  · rintro j - f _ s t k ⟨rfl, hb⟩ -
    refine .ret ⟨⟨⟨rfl, ?_⟩, hb⟩, by simp only [Price.at]; omega⟩
    change (_root_.Cost.Data.code (f.recoveryData, f.ctx, f.msg, f.sig)).size ≤ _ at hb
    change (_root_.Cost.Data.code (f.recoveryData, f.ctx, f.msg, f.sig, f.sig)).size ≤ _
    simp only [size_pair] at *; omega
end Rime.Counted.Outer
