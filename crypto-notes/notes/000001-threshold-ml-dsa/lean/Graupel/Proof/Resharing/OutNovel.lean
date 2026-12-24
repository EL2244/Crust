import Graupel.Proof.Resharing.OutCore
import Graupel.Proof.Resharing.OutHid
import Graupel.Proof.Resharing.OutMu
import Graupel.Proof.Resharing.OutRisk
open Common.Hop
/-! # Graupel across resharing: the nonces of honest parties are new -/
noncomputable section
namespace Graupel.Reshare.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right)
open Common.Hop (play val raise)
open Common (Nothing Layer Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono play_le avg_serve serve_onto)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z α β τ : Type} {V : Z → Type}

/-! ## Tools -/
theorem leaves_boxed {P : α → Prop} {p : Prog (Empty ⊕ Z) (Two Nothing V) α} (h : Leaves P p) : Leaves P (boxed p) := by
  rw [boxed, right_eq]; exact leaves_via (leaves_via h _) _
/-- Two last steps after one run, where the second is as good as the first unless Good fails. -/
theorem split_rare [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (l l' : α → Prog Z V Bool) (Good : α → Prop)
    {n : ℕ} (h : ∀ G r, Good r → fixed G (l r) true ≤ fixed G (l' r) true)
    (rare : ∀ G, avg (fixed G p) (fun r => fails (Good r)) ≤ (2 ^ n)⁻¹) :
    (lazy ν (p >>= l) (fun _ => none) true).toReal ≤ (lazy ν (p >>= l') (fun _ => none) true).toReal + 1 / 2 ^ n := by
  have top : ((2 ^ n)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ n : ℝ) = ((2 ^ n)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le ν _ _ (pure false) 1 _ fun G => ?_)
  rw [fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left (rare G)) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases g : Good r
  · exact le_add_right (h G r g)
  · exact le_add_left ((PMF.coe_le_one ..).trans_eq (if_neg g).symm)
theorem split_chain (F : Prims E L kem.CT) (C) {fin fin' : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans Bool}
    (B : Game (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool) [∀ z, Countable (B.V z)] (A : Adversary F)
    (Good : Players F × B.σ → Prop) (n : ℕ) (h : ∀ f w, Good w → fin f w.1 = fin' f w.1)
    (rare : ∀ G, avg (fixed G (staging F C B A)) (fun r => fails (Good r.2)) ≤ (2 ^ n)⁻¹) :
    Game.chance ((players F C fin).comp B) A ≤ Game.chance ((players F C fin').comp B) A + 1 / 2 ^ n := by
  rw [chain_chance, chain_chance]
  exact split_rare _ _ _ _ (fun r => Good r.2) (fun G r good => by unfold ending; rw [h _ _ good]) rare
theorem pow_ratio {a b n : ℕ} (e : a + n = b) : ((2 ^ a : ℕ) : ℝ≥0∞) * (2 ^ b)⁻¹ = (2 ^ n)⁻¹ := by
  have top : (2 ^ a : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [← e, pow_add, ENNReal.mul_inv (.inl (by positivity)) (.inl top), ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_inv_cancel (by positivity) top, one_mul]
/-- Round 1 after the draw of the nonce. -/
def greeting (c : Core E L) (r : ℕ) (q : Request L) (me : Number) (fresh : Seed) (tid nonce : Digest) :
    Steps E L CT (Moved E L CT) := (fun sent => (.inr (.greeting nonce sent), c.put r (.greeted ⟨q, me, fresh⟩ tid nonce))) <$>
  whenever (q.Keyed me) fun k => keys (.send r me fresh k tid (q.seat k))
theorem greet_eq (c : Core E L) (r q me) : (Prod.map .inr id <$> greet c r q me : Steps E L CT (Moved E L CT)) =
    sample (unif Seed) >>= fun fresh => digestOf (q.task c.names) >>= fun tid => keys (.draw me fresh .nonce tid) >>= fun nonce =>
      greeting c r q me fresh tid nonce := by
  simp only [greet, then_map, greeting]; rfl
theorem avg_greet (F : Prims E L kem.CT) (ora : (z : Oracles) → Prog Z V z.Ans) (box : Box L kem.CT V τ) (G) (s)
    (c : Core E L) (r q me l t φ) : avg (fixed G ((Prod.map .inr id <$> greet c r q me).serve (served F ora box s) (l, t))) φ =
      let tid := F.hash (.inr (q.task c.names))
      avg (unif Seed) fun σ => avg (fixed G (box (s, .draw me σ .nonce tid) t)) fun y =>
        avg (fixed G ((greeting c r q me σ tid y.1).serve (served F ora box s)
          (drawn (hashed l (.inr (q.task c.names))) (KeyCall.draw (CT := kem.CT) me σ .nonce tid) y.1, y.2))) φ := by
  rw [greet_eq]
  refine (Hyb.avg_bind' ..).trans (congrArg _ (funext fun σ => ?_))
  show avg (fixed G (served F ora box s (.key (.draw me σ .nonce _)) (_, t) >>= _)) _ = _
  rw [served, map_then, fixed_bind, Hyb.avg_bind']
  rfl
theorem greeting_kept {c : Core E L} {r q me} {P : Moved E L CT → Prop} (h : Leaves P (Prod.map .inr id <$> greet c r q me))
    (σ tid v) : Leaves P (greeting c r q me σ tid v) := by rw [greet_eq] at h; exact h σ tid v
/-- Round 2 after the hash that names the run. -/
def linking (c : Core E L) (r : ℕ) (o : Role L) (tid rid : Digest) (caps : Number → Option CT) : Steps E L CT (Moved E L CT) :=
  (each 256 fun k => (caps k).elim (pure ()) fun got => keys (.link r o.me k tid got)) >>= fun _ =>
  (fun t => (.inr (.tags t), c.put r (.joined o rid))) <$> o.tags r o.q.Old rid .joined rid
theorem joining_eq (c : Core E L) (r o tid u) (caps : Number → Option CT) : Prod.map .inr id <$> joining c r o tid u caps =
    digestOf (.run tid u) >>= fun rid => linking c r o tid rid caps := by
  simp only [joining, linking, then_map, map_twice]; rfl
theorem linking_joined (c : Core E L) (r o tid rid) (caps : Number → Option CT) :
    Leaves (fun y => y.2.runs r = .joined o rid) (linking c r o tid rid caps) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => update_self ..
theorem requests_start {F : Prims E L kem.CT} (w : Log (scheme F)) (i r g new aux o n) :
    requests (w.add (.step i r (.inl (.reshare g new aux)) o n)) = requests w + 1 := Nat.add_comm ..
theorem greeted_after {F : Prims E L kem.CT} {g : Players F} {i r x y l j a o tid n} (k : Kept (g.core i) r x y)
    (h : ((after F g i r x y l).core j).runs a = .greeted o tid n) :
    (g.core j).runs a = .greeted o tid n ∧ (j, a) ≠ (i, r) ∨ j = i ∧ a = r ∧ y.2.runs r = .greeted o tid n := by
  by_cases e : j = i
  · subst e
    have h : y.2.runs a = _ := (congrArg (·.runs a) (update_self j y.2 g.core)).symm.trans h
    by_cases b : a = r
    · exact .inr ⟨rfl, b, b ▸ h⟩
    · exact .inl ⟨k.runs a b ▸ h, fun u => b (Prod.ext_iff.1 u).2⟩
  · exact .inl ⟨(congrArg (·.runs a) (update_of_ne e y.2 g.core)).symm.trans h, fun u => e (Prod.ext_iff.1 u).1⟩

/-! ## The invariant -/
/-- W holds the nonces that were drawn and the entries of the lists of nonces. -/
def Known (W : Finset Digest) (l : Trace E L) : Prop :=
  ∀ e ∈ l.runs, ∀ u, (e = .inr u ∨ ∃ tid v k, e = .inl (.run tid v) ∧ v k = some u) → u ∈ W
variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)
abbrev Lasting (L : Line) (kem : Kem) := ((Seat L → kem.EK) × (Seat L → Ring kem)) × Vault L kem.CT
def Plain (W : Finset Digest) (u : Trace E L × Lasting L kem) : Prop := Hid C u.2.2 ∧ Novel u.1 ∧ Known W u.1
def Hides (_ : KeyCall L kem.CT) (t t' : Lasting L kem) : Prop := Hid C t.2 → Hid C t'.2
/-- Each run that waits for round 2 may still add 256 entries. -/
def Unseen (w : Players F × Lasting L kem) : Prop := Tidy C w.1 ∧ ∃ (W : Finset Digest) (S : Finset (Seat L × ℕ)),
  Plain C W (w.1.trace, w.2) ∧ (∀ i r o tid n, (w.1.core i).runs r = .greeted o tid n → (i, r) ∈ S) ∧
  W.card + 256 * S.card ≤ 257 * requests w.1.log
def noisy : Ask E L CT → Bool | .key (.draw _ _ .nonce _) | .hash (.inr (.run ..)) => true | _ => false
theorem still_greeting (c : Core E L) (r q me σ tid v) : Law.Calls (noisy (CT := CT)) (greeting c r q me σ tid v) 0 :=
  Law.calls_map.2 (free_whenever fun _ => free_call rfl)
theorem still_linking (c : Core E L) (r o tid rid) (caps : Number → Option CT) : Law.Calls noisy (linking c r o tid rid caps) 0 :=
  calls_add (n := 0) (m := 0) (calls_each (n := 0) fun k => by cases caps k; exacts [calls_pure _, free_call rfl]) fun _ =>
    Law.calls_map.2 (free_whenever fun _ => free_call rfl)
variable {F C moment} {W W' : Finset Digest} {u : Trace E L × Lasting L kem}
theorem plain_quiet {m : Ask E L kem.CT → Bool} (le : ∀ x, m x = false → noisy x = false) {p : Steps E L kem.CT α}
    (q : Law.Calls m p 0) (s : Plain C W u) : Runs F (Hides C) p u fun _ => Plain C W := by
  refine runs_quiet q (fun x u e s => ?_) (fun x u y t e s n => ?_) s
  · rcases x with x | x
    · exact s
    · refine ⟨s.1, List.pairwise_cons.2 ⟨fun _ _ _ => nofun, s.2.1⟩, fun a m v h => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · rcases h with h | ⟨_, _, _, h, _⟩ <;> cases h
        cases le _ e
      · exact s.2.2 a m v h
  · have : drawn u.1 x y = u.1 := by
      have := le _ e
      unfold drawn; split
      · cases this
      · rfl
    rw [this]; exact ⟨n s.1, s.2⟩
theorem plain_list (s : Plain C W u) (tid v) :
    Plain C (W ∪ Finset.univ.image fun k => (v k).getD 0) (hashed u.1 (.inr (.run tid v)), u.2) := by
  refine ⟨s.1, List.pairwise_cons.2 ⟨fun _ _ _ => nofun, s.2.1⟩, fun a m x h => ?_⟩
  rcases List.mem_cons.1 m with rfl | m
  · rcases h with h | ⟨_, _, k, h, e⟩ <;> cases h
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [e]; rfl⟩)
  · exact Finset.mem_union_left _ (s.2.2 a m x h)
theorem plain_nonce (s : Plain C W u) {x} (new : x ∉ W) (me fresh tid) :
    Plain C (insert x W) (drawn u.1 (KeyCall.draw (L := L) (CT := kem.CT) me fresh .nonce tid) x, u.2) := by
  refine ⟨s.1, List.pairwise_cons.2 ⟨fun a m y e => ?_, s.2.1⟩, fun a m y h => ?_⟩
  · cases e
    exact ⟨fun e => new (s.2.2 a m _ (.inl e)), fun tid v k e e' => new (s.2.2 a m _ (.inr ⟨tid, v, k, e, e'⟩))⟩
  · rcases List.mem_cons.1 m with rfl | m
    · rcases h with h | ⟨_, _, _, h, _⟩ <;> cases h
      exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (s.2.2 a m y h)
variable (F C) (G : (z : Oracles ⊕ Spot L kem.CT) → Joint Spot.Ans z)
abbrev fresher : Box L kem.CT (Joint (Spot.Ans (L := L) (CT := kem.CT))) (Lasting L kem) := fun x t => boxed ((named F C 2 sound).host x t)
theorem fresher_hides (s x t) : ∀ y ∈ (fixed G (fresher F C (s, x) t)).support, Hides C x t y.2 := fun y m h =>
  leaves_fixed G (P := fun y => Hid C y.2.2) (leaves_boxed (leaves_then (hid_vault F (by decide) _ _ _ h) fun _ => id)) y m
theorem fresher_nonce {s} {t : Lasting L kem} (hs : s ∉ C) (h : Hid C t.2) (me fresh tid) :
    fresher F C (s, .draw me fresh .nonce tid) t = (·, t) <$> sample (unif Digest) := by
  obtain ⟨n, e⟩ := h.coin hs me
  simp only [fresher, named, stores, vault, e]
  rfl
variable {F C}
theorem unseen_step (w : Players F × Lasting L kem) (i r x) (good : Unseen F C w) (ok : Allowed F w.1.log i r x) :
    Rare (fixed G (stepping F cell (fresher F C) w i r x)) (fun y => Unseen F C (next F w i r x y))
      (fun y => requests (next F w i r x y).1.log) (requests w.1.log) (2 ^ 32) (257 * (2 ^ 512)⁻¹) := by
  obtain ⟨tidy, W, S, plain, waits, few⟩ := good
  have kept := step_kept (w.1.core i) r x
  rcases step_kinds (w.1.core i) r x with ⟨q, still⟩ | ⟨q, me, ⟨g, new, aux, rfl⟩, -, e⟩ | ⟨o, tid, n, u, caps, now, -, e⟩
  · refine .inl fun y m => ?_
    obtain ⟨⟨a, b⟩, d⟩ := (((plain_quiet (by rintro (_ | (_ | (_ | _ | _ | _)) | (_ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _)) <;>
      simp [loud, noisy]) q plain).leaves kept).leaves still).support G (fresher_hides F C G i) y m
    refine ⟨⟨tidy.after ok b _, W, S, a, fun j k o tid n h => ?_, few.trans (Nat.mul_le_mul_left _ (requests_le ..))⟩, requests_le ..⟩
    rcases greeted_after b h with h | ⟨rfl, rfl, h⟩
    exacts [waits _ _ _ _ _ h.1, waits _ _ _ _ _ (d _ _ _ h)]
  · refine .inr ⟨fun y _ => ⟨(requests_start ..).ge, (requests_add ..).trans_le ok.2.1.2.2⟩, ?_⟩
    have hi : i ∉ C := fun m => ok.1 ((tidy.corrupt i).2 m)
    rw [e] at kept
    unfold stepping
    rw [e, avg_greet]
    refine (avg_le_avg fun σ _ => ?_).trans_eq (avg_const ..)
    have plain' : Plain C W (hashed w.1.trace (.inr (q.task (w.1.core i).names)), w.2) := plain_quiet (F := F) (m := noisy) (fun _ => id)
      (p := digestOf (q.task (w.1.core i).names)) (free_call rfl) plain
    rw [fresher_nonce F C hi plain.1]
    refine (Hyb.avg_bind' ..).trans_le (le_trans (le_of_eq (congrArg _ (funext fun _ => avg_pure ..))) <| (misses W (fun _ => Hyb.avg_le_one _ fun _ => fails_le _) fun v new => ?_).trans ?_)
    · refine fails_none fun y m => ?_
      obtain ⟨a, b⟩ := ((plain_quiet (fun _ => id) (still_greeting ..)
        (plain_nonce plain' new me σ _)).leaves (greeting_kept kept σ _ v)).support G (fresher_hides F C G i) y m
      refine ⟨tidy.after ok b _, _, insert (i, r) S, a, fun j k o tid n h => ?_, ?_⟩
      · rcases greeted_after b h with h | ⟨rfl, rfl, -⟩
        exacts [Finset.mem_insert_of_mem (waits _ _ _ _ _ h.1), Finset.mem_insert_self ..]
      · have := Finset.card_insert_le v W; have := Finset.card_insert_le (i, r) S
        refine le_of_le_of_eq ?_ (congrArg (257 * ·) (requests_start ..).symm)
        omega
    · rw [card_bytes, ← mul_assoc]
      exact mul_le_mul_left (by exact_mod_cast (by omega : W.card ≤ requests w.1.log * 257)) _
  · refine .inl fun y m => ?_
    have runs : Runs F (Hides C) ((w.1.core i).step r x) (w.1.trace, w.2) fun y u' =>
        Plain C (W ∪ Finset.univ.image fun k => (u k).getD 0) u' ∧ ∃ rid, y.2.runs r = .joined o rid := by
      rw [e, joining_eq]
      exact ((plain_quiet (fun _ => id) (still_linking _ r o tid (F.hash (.inr (.run tid u))) caps) (plain_list plain tid u)).leaves
        (linking_joined ..)).mono fun _ _ h => ⟨h.1, _, h.2⟩
    obtain ⟨⟨a, rid, d⟩, b⟩ := (runs.leaves kept).support G (fresher_hides F C G i) y m
    refine ⟨⟨tidy.after ok b _, _, S.erase (i, r), a, fun j k o tid n h => ?_, ?_⟩, requests_le ..⟩
    · rcases greeted_after b h with h | ⟨-, -, h⟩
      · exact Finset.mem_erase.2 ⟨h.2, waits _ _ _ _ _ h.1⟩
      · rw [d] at h; cases h
    · have := Finset.card_union_le W (Finset.univ.image fun k => (u k).getD 0)
      have := Finset.card_image_le (s := Finset.univ) (f := fun k => (u k).getD 0)
      have := Finset.card_erase_add_one (waits _ _ _ _ _ now)
      refine le_trans ?_ (few.trans (Nat.mul_le_mul_left _ (requests_le ..)))
      simp only [Finset.card_univ, Fintype.card_fin] at *
      omega
instance : ∀ z : Spot L CT, Countable z.Ans := fun z => inferInstanceAs (Countable (PrfIn.Ans z.2))
theorem novel_of {fin fin' : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans Bool}
    (same : ∀ f g, Novel g.trace → fin f g = fin' f g) (A : Adversary F) :
    Game.chance ((players F C fin).comp (named F C 2 sound)) A ≤
      Game.chance ((players F C fin').comp (named F C 2 sound)) A + 1 / 2 ^ 440 := by
  have : ∀ z, Countable ((named F C 2 sound).V z) := fun z => inferInstanceAs (Countable (PrfIn.Ans z.2))
  refine split_chain F C (named F C 2 sound) A (Unseen F C) 440 (fun f w good => ?_) fun G => ?_
  · obtain ⟨-, _, _, h, -⟩ := good
    exact same _ _ h.2.1
  · refine (stage_rare F C cell (fresher F C) (boxed ((named F C 2 sound).first ())) G (Unseen F C) requests (2 ^ 32)
      (257 * (2 ^ 512)⁻¹) (fun k m d => ?_) (unseen_step G) A).trans ?_
    · refine ⟨tidy_begun .., ∅, ∅, ⟨?_, List.pairwise_of_forall_mem_list fun _ a _ _ _ e => ?_, fun _ a _ e => ?_⟩, nofun, Nat.zero_le _⟩
      rotate_left
      · obtain ⟨_, rfl⟩ := mem_first a; cases e
      · obtain ⟨_, rfl⟩ := mem_first a; rcases e with e | ⟨_, _, _, e, -⟩ <;> cases e
      exact leaves_fixed G (P := fun y => Hid C y.2.2) (leaves_boxed (leaves_map _ fun _ => hid_start (by decide) _)) k m
    · refine (left_zero (m := 2 ^ 63) (by norm_num)).trans (le_of_le_of_eq ?_ (pow_ratio (a := 72) (b := 512) rfl))
      rw [← mul_assoc]
      exact mul_le_mul_left (by exact_mod_cast (by norm_num : 2 ^ 63 * 257 ≤ 2 ^ 72)) _
theorem novel (A : Adversary F) :
    (staged F C moment 2 (Apart F)).chance A ≤ (staged F C moment 2 (Both F)).chance A + 1 / 2 ^ 440 :=
  novel_of (fun _ g h => by unfold verdict; rw [show Both F g.trace = Apart F g.trace from propext (and_iff_left h)]) A
end Graupel.Reshare.Out
