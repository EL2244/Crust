import Refine.FrazilRobust.Proof.Case.Shared
import Refine.FrazilRobust.Proof.Draw
import Refine.SeedEngineFirm.Proof.Mirror.Clone
/-! # Readers, blank sheets, and the kinds 2, 4 and 6 -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire Plan)
open seed_engine.store (Data)
open frazil_robust.letter (Reader)
open seed_engine.firm.dispute (Basic)
variable {α β γ σ τ : Type} {Q : γ → Except Abort β → Prop}

/-- A call that may refuse, against a part of the script. -/
theorem via {δ : Type} {c : Result (Res δ)} {rel : δ → α → Prop} {x : Calling α} (hc : Tracks c (Matches rel) x) {k : Res δ → Result γ} {f}
    (he : ∀ e, k (.Err e) ⦃ y => Q y (.error e) ⦄) (ho : ∀ a y, x.run = ok (.ok y) → rel a y → Tracks (k (.Ok a)) Q (f y)) : Tracks (c >>= k) Q (x >>= f) :=
  .bind (fun y e => .step (hc _ e) fun _ m => let ⟨a, u, v⟩ := matches_ok' m; u ▸ ho a y e v) fun e u => spec_bind (hc _ u) fun _ m => matches_err' m ▸ he e
theorem all_get {l : List ℕ} {p : ℕ → Prop} {n : ℕ} (h : n = l.length) : (true = true ∧ ∀ j, (0#usize : Usize).val ≤ j → j < n → p l[j]!) ↔ ∀ j ∈ l, p j := by
  subst h
  simp only [true_and, List.forall_mem_iff_forall_getElem]
  exact ⟨fun c i h => getElem!_pos l i h ▸ c i (by simp) h, fun c i _ h => (getElem!_pos l i h).symm ▸ c i h⟩
theorem mem_pairsOf {a b : ℕ} : ∀ {l : List ℕ}, (a, b) ∈ pairsOf l → a ∈ l ∧ b ∈ l
  | j :: l, h => by
    rcases List.mem_append.1 h with c | c
    · obtain ⟨x, m, ⟨⟩⟩ := List.mem_map.1 c; simp [m]
    · have := mem_pairsOf c; simp [this]
theorem flatMap_cut {α β : Type} {n : ℕ} (f : α → List β) : ∀ {l : List α}, (∀ a ∈ l, (f a).length = n) → ∀ {i} (h : i < l.length),
    ((l.flatMap f).drop (n * i)).take n = f l[i]
  | a :: l, e, 0, _ => by simp [e a (by simp)]
  | a :: l, e, i + 1, h => by
    rw [List.flatMap_cons, show n * (i + 1) = (f a).length + n * i by rw [e a (by simp)]; ring, List.drop_length_add_append]
    exact flatMap_cut f (fun b m => e b (by simp [m])) (by simpa using h)
@[simp] theorem empty_val (T : Type) : (Std.Array.empty T).val = [] := rfl

/-! ## Readers -/
/-- The reader stands before the bytes u. -/
def Before (r : Reader) (b : Slice U8) (u : Bytes) : Prop := r.val ≤ b.val.length ∧ (bytes b.val).drop r.val = u
theorem cut_add (m n : ℕ) (u : Bytes) (f : Bytes × Bytes → Calling β) :
    plainly (cutOff (m + n) u) >>= f = plainly (cutOff m u) >>= fun x => plainly (cutOff n x.2) >>= fun y => f (x.1 ++ y.1, y.2) := by
  unfold cutOff
  by_cases c : m ≤ u.length
  · simp only [c, if_true, plainly_ok, pure_bind, List.length_drop, List.drop_drop, ← List.take_add, show n ≤ u.length - m ↔ m + n ≤ u.length by omega]
    split <;> simp only [plainly_ok, pure_bind, plainly_error, List.take_add]
  · rw [if_neg c, if_neg (by omega), plainly_error, plainly_error]
theorem cut_with {T : Type} {r : Reader} {b : Slice U8} {u} (h : Before r b u) (n : ℕ) {c : Result (Res T × Reader)} (P : T → Bytes → Prop)
    (c0 : b.val.length < r.val + n → c = ok (.Err .Malformed, r))
    (c1 : r.val + n ≤ b.val.length → ∃ y r', c = ok (.Ok y, r') ∧ P y (((bytes b.val).drop r.val).take n) ∧ r'.val = r.val + n)
    {k : Res T × Reader → Result γ} {f} (he : k (.Err .Malformed, r) ⦃ y => Q y (.error .Malformed) ⦄)
    (ho : ∀ y r' a v, P y a → a.length = n → Before r' b v → Tracks (k (.Ok y, r')) Q (f (a, v))) : Tracks (c >>= k) Q (plainly (cutOff n u) >>= f) := by
  obtain ⟨h, rfl⟩ := h
  unfold cutOff
  split <;> rename_i c
  · obtain ⟨y, r', rfl, p, e⟩ := c1 (by simp at c; omega)
    rw [plainly_ok, pure_bind, bind_tc_ok]
    exact ho y r' _ _ p (by simpa using c) ⟨by simp at c; omega, by rw [e, List.drop_drop]⟩
  · rw [c0 (by simp at c; omega), plainly_error, bind_tc_ok]
    exact .plainly he
section
variable {r : Reader} {b : Slice U8} {u} (h : Before r b u)
include h
theorem cut_take (n : Usize) {m} (hn : n.val = m) {k f} (he : k (.Err .Malformed, r) ⦃ y => Q y (.error .Malformed) ⦄)
    (ho : ∀ (y : Slice U8) r' v, y.val.length = m → Before r' b v → Tracks (k (.Ok y, r')) Q (f (bytes y.val, v))) :
    Tracks (Reader.take r b n >>= k) Q (plainly (cutOff m u) >>= f) :=
  cut_with h m (bytes ·.val = ·) (hn ▸ take_err r b n) (fun c => let ⟨y, r', e, p, q⟩ := take_ok r b n (hn ▸ c); ⟨y, r', e, by rw [p, bytes_take, bytes_drop, hn], hn ▸ q⟩)
    he fun y r' _ v p l => p ▸ ho y r' v (by rwa [← p, bytes_length] at l)
theorem cut_digest {k f} (he : k (.Err .Malformed, r) ⦃ y => Q y (.error .Malformed) ⦄)
    (ho : ∀ (y : Digest) r' v, Before r' b v → Tracks (k (.Ok y, r')) Q (f (bytes y.val, v))) : Tracks (Reader.digest r b >>= k) Q (plainly (cutOff 64 u) >>= f) :=
  cut_with h 64 (bytes ·.val = ·) (digest_err r b) (fun c => let ⟨y, r', e, p, q⟩ := digest_ok r b c; ⟨y, r', e, by rw [p, bytes_take, bytes_drop], q⟩)
    he fun y r' _ v p _ => p ▸ ho y r' v
theorem cut_byte (W : Words64) {k f} (he : k (.Err .Malformed, r) ⦃ y => Q y (.error .Malformed) ⦄)
    (ho : ∀ (y : Usize) r' a v, y.val = a.val → Before r' b v → Tracks (k (.Ok y, r')) Q (f ([a], v))) :
    Tracks (Reader.number r b 1#usize >>= k) Q (plainly (cutOff 1 u) >>= f) :=
  cut_with h 1 (·.val = number ·) (number_err r b 1#usize) (fun c => number_ok W r b 1#usize c (by simp)) he fun y r' a v p l => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 l
    exact ho y r' x v (by simpa [number] using p)
theorem Before.end : Reader.end r b = ok (if u = [] then .Ok () else .Err .Malformed) := by
  rw [end_eq, ← h.2, if_congr (show (bytes b.val).drop r.val = [] ↔ r.val = b.val.length by have := h.1; simp; omega) rfl rfl]
theorem Before.rest : Reader.rest r b ⦃ x => bytes x.val = u ⦄ := spec_mono (rest_spec r b h.1) fun _ e => by rw [e, bytes_drop, h.2]
end
theorem below_spec (l : Slice Usize) (n : Usize) : case.below l n ⦃ r => (r = true ↔ ∀ j ∈ nats l.val, j < n.val) ⦄ := by
  unfold case.below case.below_loop
  refine spec_mono (all_loop _ (fun i => (nats l.val)[i]! < n.val) _ _ _ (by simp) ?_ ?_) fun r h => h.trans (all_get (p := (· < n.val)) (by simp))
  · intro i it it' x _ hi e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [case.below_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat l i hi, nats_at hi, spec_ok]
    exact ⟨_, rfl, by simp⟩
  · intro it it' x e
    simp [case.below_loop.body, e]
theorem within_spec (U : U32) (l : Slice Usize) (hl : ∀ j ∈ nats l.val, j < 32) : case.within U l ⦃ r => (r = true ↔ Within U.val (nats l.val)) ⦄ := by
  unfold case.within case.within_loop
  refine spec_mono (all_loop _ (fun i => U.val.testBit (nats l.val)[i]!) _ _ _ (by simp) ?_ ?_) fun r h => h.trans (all_get (p := (U.val.testBit ·)) (by simp))
  · intro i it it' x _ hi e
    have hi : i.val < l.val.length := by simpa using hi
    have := hl _ (List.mem_map_of_mem (List.getElem_mem hi))
    simp only [case.within_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat l i hi, lift, nats_at hi]
    step as ⟨a, ha⟩
    exact ⟨_, rfl, by rw [Bool.and_eq_true, decide_eq_true_eq, has_bit ha rfl]⟩
  · intro it it' x e
    simp [case.within_loop.body, e]
theorem source_tracks (W : Words64) {sh : Share} (hp : Robust sh.group.profile) {r : Reader} {b : Slice U8} {u} (h : Before r b u) (l : Slice Usize)
    (hl : ∀ j ∈ nats l.val, j < 32) {k f} (he : ∀ e r', k (.Err e, r') ⦃ y => Q y (.error e) ⦄)
    (ho : ∀ s r' v, IsSource sh.group s → Within (crew s) (nats l.val) → Before r' b v → Tracks (k (.Ok s, r')) Q (f (s, v))) :
    Tracks (case.source sh.group b r l >>= k) Q (plainly (sourceFor sh u (nats l.val)) >>= f) := by
  have := huge W
  have e : plainly (sourceFor sh u (nats l.val)) = plainly (cutOff 171 u) >>= fun x => plainly (sourceIn sh.group x.1) >>= fun s =>
      test (Within (crew s) (nats l.val)) .Order >>= fun _ => pure (s, x.2) := by
    unfold sourceFor
    rcases cutOff 171 u with _ | x
    · rw [plainly_error]; rfl
    rw [plainly_ok, pure_bind, ok_bind]
    rcases sourceIn sh.group x.1 with _ | s
    · rw [plainly_error]; rfl
    rw [plainly_ok, pure_bind, ok_bind]
    by_cases c : Within (crew s) (nats l.val)
    · rw [test_pos c, need_pos _ c, pure_bind]; rfl
    · rw [test_neg c, need_neg _ c, plainly_error]; rfl
  simp only [e, bind_assoc, case.source, bind_assoc_eq, pure_bind]
  refine .step (sources_holds W).1 fun n hn => cut_take h n hn (by simpa using he _ _) fun v r' x lv h' => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc_eq]
  refine .step ((SeedEngineFirm.Proof.births_holds W).2.2 sh.group.kid sh.group.setup v) ?_
  rintro (z | z) hz
  swap
  · exact absurd hz.2 (by omega)
  obtain ⟨z1, z2, z3⟩ := hz
  have lz := congrArg List.length z3
  rw [birth_length, bytes_length] at lz
  simp only [branch_ok, bind_tc_ok, bind_assoc_eq]
  refine via (.plainly (by simpa only [← sourceIn_birth z1 z2, z3] using source_new W _ hp z (by omega))) (fun _ => by simpa using he _ _) ?_
  rintro s _ e rfl
  simp only [branch_ok, bind_tc_ok, preparers_eq, bind_assoc_eq]
  refine .step (within_spec _ l hl) fun t ht => .test (fun c => ?_) fun c => ?_
  · simpa [ht.2 c] using ho _ r' x (sourceIn_ok (ok_inj e)).1 c h'
  · simpa [mt ht.1 c] using he _ _

/-! ## Sheets -/
/-- A loop that works on each sheet in place, up to the first refusal. -/
theorem each_loop (view : τ → List σ) (res : τ → Res Unit) (fin : τ → γ) (g : σ → Calling σ) {body} (n : Usize) (s : τ) (hn : n.val = (view s).length) (h0 : res s = .Ok ())
    (hs : ∀ (i : Usize) it it' x (hi : i.val < (view x).length), nextOf it = ok (some i, it') → res x = .Ok () → Tracks (body (it, x))
      (fun y r => ∃ x', y = cont (it', x') ∧ Matches (fun _ a => view x' = (view x).set i.val a) (res x') r) (g (view x)[i.val]))
    (he : ∀ (i : Usize) it it' x e, nextOf it = ok (some i, it') → res x = .Err e → body (it, x) = ok (cont (it', x)))
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done (fin x))) :
    Tracks (loop body (⟨0#usize, n⟩, s)) (fun z r => ∃ x, z = fin x ∧ Matches (fun _ a => view x = a) (res x) r) ((view s).mapM g) := by
  rw [mapM_eq_foldlM]
  refine (guarded body _ _ res fin (fun i x a => a.length = i ∧ view x = a ++ (view s).drop i) n s [] hn ⟨h0, rfl, rfl⟩ ?_ he hd).mono
    fun _ _ ⟨x, e, m⟩ => ⟨x, e, matches_mono (fun _ _ h => by simpa using h.2) _ _ m⟩
  rintro i it it' x a hi e ok' ⟨h1, h2⟩ r u
  obtain ⟨z, u', rfl⟩ := run_map_ok u
  have lt : i.val < (view x).length := by simp [h2]; omega
  refine spec_mono (hs i it it' x lt e ok' z (by simpa [h2, ← h1] using u')) ?_
  rintro _ ⟨x', rfl, m⟩
  refine ⟨_, rfl, ?_⟩
  rcases z with z | z
  · rw [matches_err' m]; rfl
  · obtain ⟨_, e1, e2⟩ := matches_ok' m
    rw [e1]
    exact ⟨by simp [h1], by rw [e2, h2, List.drop_eq_getElem_cons hi, List.set_append_right _ _ h1.le, h1, Nat.sub_self, List.set_cons_zero]; simp⟩
variable [X : Ext] {k : Keys}
theorem blank_tracks (k : Keys) (l : Slice Usize) {c : alloc.vec.Vec Sheet → Result γ} {f} (h : ∀ v : alloc.vec.Vec Sheet, Tracks (c v) Q (f v.val)) :
    Tracks (case.blank k l >>= c) Q (((nats l.val).mapM fun j => ask (Sheet.new k.terms (word j) (some k))) >>= f) := by
  rw [mapM_eq_foldlM]
  refine .both (P := fun v r => r = .ok v.val) ?_ (fun v _ e => by cases e; exact h v) fun _ _ e => by cases e
  unfold case.blank case.blank_loop
  refine Tracks.fold _ _ _ (fun i (v : alloc.vec.Vec Sheet) r => r = .ok v.val ∧ v.val.length = i) _ _ _ (by simp) (by simp) ?_ (fun _ _ _ _ _ _ _ h => by cases h.1) ?_
  · rintro i it it' v _ hi e ⟨⟨⟩, lv⟩
    have hi : i.val < l.val.length := by simpa using hi
    have := l.property
    simp only [case.blank_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat l i hi, nats, List.getElem_map, word_self]
    refine .map (.ask fun s e => .pure ?_)
    rw [e, bind_tc_ok]
    step as ⟨v', hv⟩
    exact ⟨_, rfl, by rw [hv], by simp [hv, lv]⟩
  · rintro it it' v r e ⟨h, -⟩
    simp [case.blank_loop.body, e, h]
theorem plain_runs (k : Keys) (l : Slice Usize) (ring) (n : Usize) (x : Data) :
    Tracks (case.plain k l (ring, n) x) (Matches (·.val = ·)) (sheetsOn k (nats l.val) [[.plain ring n.val x]]) := by
  simp only [case.plain, sheetsOn, List.foldlM_cons, List.foldlM_nil, bind_pure, Entry.on, word_self, case.plain_loop]
  refine blank_tracks k l fun v => .last (each_loop (fun (y : alloc.vec.Vec Sheet × Res Unit) => y.1.val) (·.2) id _ _ (v, .Ok ()) (by simp) rfl ?_ ?_ ?_) ?_
  · rintro i it it' ⟨y, _⟩ hi e rfl
    simp only [case.plain_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true, vmx, vmut y i hi]
    exact .last (took _) fun ⟨r, s⟩ _ h => (spec_ok _).2 ⟨_, rfl, matches_mono (fun _ _ e => e ▸ alloc.vec.Vec.set_val_eq ..) _ _ h⟩
  · rintro i it it' ⟨y, _⟩ a e rfl
    simp [case.plain_loop.body, e, core.result.Result.is_ok]
  · rintro it it' ⟨y, _⟩ e
    simp [case.plain_loop.body, e]
  · rintro _ (a | a) ⟨⟨y, r⟩, rfl, h⟩
    · cases matches_err' h; simp
    · obtain ⟨_, rfl, h⟩ := matches_ok' h; simpa using h

/-! ## Kinds 4 and 2 -/
variable {aes : Cipher} {sh : Share}
omit X in
theorem set_lt {n : ℕ} {u K} (h : orElse .Malformed (setIn n u) = .ok K) : K.length ≤ 8 ∧ ∀ y ∈ K, y < n := by
  obtain ⟨h, l⟩ := Option.filter_eq_some_iff.1 (orElse_ok h)
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨by simpa using l, fun y hy => List.mem_range.1 (List.mem_of_mem_filter hy)⟩
/-- The points of all keys of some attempts. -/
theorem key_points (S : Sound aes) (H : Holds sh k) {s} (hs : IsSource sh.group s) (set : Slice Usize) (hl : set.val.length ≤ 8) (hy : ∀ y ∈ set.val, y.val < 128)
    {c : frazil.sources.Expanded → Result γ} {P} (h : ∀ x, elsK x.k.val = pointsOf aes k s (keysOf sh.group.profile s (nats set.val)) →
      x.k.val.length = sh.group.profile.t.val * (sh.group.profile.t.val + 1) / 2 * set.val.length → c x ⦃ P ⦄) :
    (case.keys_of sh.group s set >>= fun v => frazil.sources.expand k s.rid v.deref (Std.Array.empty _).to_slice >>= c) ⦃ P ⦄ := by
  have hp := H.share.group.row
  have t := hp.numbers
  refine spec_bind (keys_of_spec S.words hp hs set (by omega) hy) fun v ⟨v1, v2⟩ => ?_
  have each (w) (hw : w ∈ v.val) : w.block.val < 2 ^ 55 ∧ w.slot.val = 0 := by
    obtain ⟨y, m, hw⟩ := List.mem_flatMap.1 (v1 ▸ List.mem_map_of_mem (f := wish) hw)
    obtain ⟨z, m', rfl⟩ := List.mem_map.1 m
    have := hy z m'
    rcases List.mem_append.1 hw with c | c <;> obtain ⟨j, hj, e⟩ := List.mem_map.1 c <;> obtain ⟨e1, e2, -⟩ := Prod.ext_iff.1 e |>.imp id Prod.ext_iff.1 <;>
      simp only [Site.noise, Site.term, siteOf, wish, noiseKey, termKey, attemptAt] at e1 e2
    · have := (mem_rising.1 hj).1; omega
    · obtain ⟨a, b⟩ := mem_pairsOf hj
      have := (mem_rising.1 a).1; have := (mem_rising.1 b).1; omega
  have b : sh.group.profile.t.val * (sh.group.profile.t.val + 1) / 2 * set.val.length ≤ 17 * 18 * 8 :=
    Nat.mul_le_mul ((Nat.div_le_self ..).trans (Nat.mul_le_mul (by omega) (by omega))) hl
  refine spec_bind (Sources.expand_spec S H.keys.1.seeded s.rid _ _ ⟨by simp; omega, fun w hw => (each w (deref_val v ▸ hw)).1⟩ ⟨by simp, by simp⟩
    fun w hw => by rw [(each w (deref_val v ▸ hw)).2]; exact H.keys.1.valid.2.2.2.2.1) fun x hx => h x ?_ ?_
  · rw [hx.k, pointsOf, ← v1, List.map_map, deref_val]; rfl
  · simpa [elsK, v2] using congrArg List.length hx.k
theorem single_runs (S : Sound aes) (H : Holds sh k) (b : Slice U8) (l : Slice Usize) (hl : ∀ j ∈ nats l.val, j < 32) :
    Tracks (case.single (sh, k) b l) (Matches (·.val = ·)) (keySheets aes sh k (bytes b.val) (nats l.val)) := by
  simp only [case.single, keySheets, frazil.key.Share.impl.group, bind_tc_ok]
  refine source_tracks S.words H.share.group.row ⟨by simp, rfl⟩ l hl (by simp) fun s r u hs _ h => ?_
  have z := (source_sizes H.share.group.row hs).2.2.2.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  refine .step h.rest fun v hv => via (.plainly (hv ▸ (((sets_holds S.words).2 _ z).2.1 v).1)) (by simp) ?_
  rintro set _ e rfl
  obtain ⟨l8, lt⟩ := set_lt (ok_inj e)
  simp only [branch_ok, bind_tc_ok, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, uncurry_apply_pair, Data.k]
  refine fun r u => key_points S H hs set.deref (by simpa using l8) (fun y m => (lt _ (List.mem_map_of_mem (deref_val set ▸ m))).trans_le z) fun x e1 _ => ?_
  rw [deref_val] at e1
  rw [← e1, dataK_of rfl, show (elsK x.k.val).length = x.k.deref.len.val by simp [elsK]] at u
  exact plain_runs k l _ _ _ r u
theorem summed_runs (S : Sound aes) (H : Holds sh k) (b : Slice U8) (l : Slice Usize) (hl : ∀ j ∈ nats l.val, j < 32) :
    Tracks (case.summed (sh, k) b l) (Matches (·.val = ·)) (lanesSheets aes sh k (bytes b.val) (nats l.val)) := by
  have W := S.words
  have hp := H.share.group.row
  simp only [case.summed, lanesSheets, frazil.key.Share.impl.group, bind_tc_ok, show 146 = 1 + (1 + (48 + (64 + 32))) from rfl, cut_add, lift,
    Array.to_slice_mut]
  refine cut_byte ⟨by simp, rfl⟩ W (by simp) fun y _ a _ hy h => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine cut_byte h W (by simp) fun i _ a' _ hi h => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine cut_take h _ rfl (by simp) fun c _ _ lc h => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine .step (core.slice.Slice.copy_from_slice.step_spec _ _ c (by simp [Slice.length, lc])) fun c' hc => cut_digest h (by simp) fun d _ _ h => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine cut_take h _ rfl (by simp) fun v _ _ lv h => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine source_tracks W hp h l hl (by simp) fun s r u hs _ h => ?_
  have z := source_sizes hp hs
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, h.end, List.singleton_append, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero,
    ← hy, ← hi, List.take_left' (show (bytes c.val).length = 48 by simpa), List.drop_left' (show (bytes c.val).length = 48 by simpa),
    show 112 = 48 + 64 from rfl, ← List.drop_drop, List.take_left' (show (bytes d.val).length = 64 by simp), List.drop_left' (show (bytes d.val).length = 64 by simp)]
  refine .test (fun e => .test (fun lt => .rich fun χ eχ => ?_) fun c => by simp [e, not_lt.1 c]) fun e => by simp [e]
  simp only [e, if_true, branch_ok, bind_tc_ok, frazil.key.Share.points, uncurry_apply_pair]
  rw [if_neg (by scalar_tac)]
  refine .step (draws_holds aes S k _ s.rid s.slots _ _ H.keys.1 hp H.keys.2.1 z.1 z.2.1 (by simp) (by simp; omega)) fun ⟨x, _⟩ ⟨hx, _⟩ => ?_
  obtain ⟨o, ho, ex⟩ : ∃ o, DrewAttempt (ofBatch aes k (bytes s.rid.val)) sh.group.profile s.slots.val y.val o ∧ x.val = [o] := by
    obtain ⟨o, _, ho, e, ex⟩ := List.forall₂_cons_left_iff.1 (show List.Forall₂ _ [y.val] _ from hx)
    exact ⟨o, ho, by rw [ex, List.forall₂_nil_left_iff.1 e]⟩
  have lanes' := H.share.vectors.lane
  rw [storedLanes, if_neg (by simp [Fixed, hp.kind.2.2.2.2.1])] at lanes'
  have sized : Sized 1280 q o.lanes.deref.val := ⟨by simpa [residues] using congrArg List.length ho.lanes, fun u hu => by
    obtain ⟨t, -, e⟩ := List.mem_map.1 (ho.lanes ▸ show u.val ∈ nats o.lanes.val from List.mem_map_of_mem (deref_val o.lanes ▸ hu))
    exact e ▸ ZMod.val_lt _⟩
  refine .step (ball_spec S _) fun g hg => ?_
  rw [Array.from_slice_val _ _ (by simpa [hc] using lc), hc] at hg
  simp only [uncurry_apply_pair, vix, vat x 0#usize (by simp [ex]), bind_tc_ok, ex, show (0#usize : Usize).val = 0 from rfl, List.getElem_cons_zero]
  refine .step (responds_holds W _ g.to_slice _ (by simp [lanes'.1, hp.lanes]) (by rw [deref_val]; exact lanes'.2) sized (by simp) fun u hu => ?_) fun p ep =>
    .step (((opens_holds W).2.2.2.2 _ hp).1 d i v χ eχ) fun w ⟨w1, w2⟩ => ?_
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 (hg ▸ Array.val_to_slice g ▸ hu)
    exact (sparse_ball _).1 t
  have same : nats p.val.val = asList (placeOf (lanes sh.group.profile) (keyLane sh) (fun i => muLane (ofBatch aes k (bytes s.rid.val)) sh.group.profile y.val i)
      (ballOf (bytes c.val))) := by
    rw [ep, deref_val, deref_val, lanes'.1, ho.lanes, Array.val_to_slice, hg]
    exact congrArg asList (congrArg₂ _ (funext fun t => by simp [asVec, residues]) (funext fun t => by rw [asChal, getElem!_pos _ _ (by rw [List.length_ofFn]; exact t.isLt), List.getElem_ofFn]))
  have lχ : χ.length = bundles sh.group.profile := by
    obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 eχ
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    simp
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Data.f]
  refine .step (((opens_holds W).2.2.2.2 _ hp).2 w.deref p.val.deref (by simpa using w2) (by simpa [← w1, elsF] using lχ) ⟨by
    rw [deref_val, ← nats_length, same, asList, List.length_ofFn], fun u hu => ?_⟩) fun t ⟨t1, t2⟩ => ?_
  · obtain ⟨j, e⟩ := List.mem_ofFn.1 (same ▸ show u.val ∈ nats p.val.val from List.mem_map_of_mem (deref_val p.val ▸ hu))
    exact e ▸ ZMod.val_lt _
  rw [deref_val, deref_val, w1, same] at t1
  rw [dataF_of t2 t1, show lanes sh.group.profile = t.deref.len.val by
    have := congrArg List.length t1
    rw [laneSums, elsF, List.length_map, List.length_map, List.length_range] at this
    simp [this]]
  exact plain_runs k l _ _ _

end Refine.FrazilRobust.Proof.Parts
