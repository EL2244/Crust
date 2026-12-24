import Refine.MoulinUnaided.Proof.HonestNet
/-! # Tosses, checks and the engine's rounds among honest signers -/
noncomputable section
namespace Refine.MoulinUnaided.Wire.Run
open Common _root_.Moulin _root_.MoulinUnaided Classical
variable {O : Calls} {ps : Parties} {ε ω : Type} {E : Engine ε ω}

theorem first_length (f : Stream) (n) : (f.first n).length = n := by simp [Stream.first]
theorem xor_back : ∀ {a b : Bytes}, a.length = b.length → xor a (xor a b) = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    have := xor_back (Nat.succ.inj h)
    simp only [xor, List.zipWith_cons_cons] at this ⊢
    rw [this, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.isLt y.isLt), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    simp
theorem commit_length (sid j title x rnd) : (commit O sid j title x rnd).length = 64 + x.length := by
  simp [commit, veil, xor, first_length]
theorem uncommit_commit (sid j title x rnd) : uncommit O sid j title (commit O sid j title x rnd) rnd x.length = some x := by
  have a : (veil O sid j title rnd x.length).1.length = 64 := by simp [veil, first_length]
  rw [uncommit, if_pos ⟨commit_length .., by rw [commit, ← a, List.take_left]⟩, commit, ← a, List.drop_left,
    xor_back (by simp [veil, first_length])]
theorem fits_many {y : Bytes} {n} : ∀ {k}, y.length = n * k → Fits (List.replicate k (.bytes n)) y := by
  intro k
  induction k generalizing y with
  | zero => intro h; obtain rfl := List.length_eq_zero_iff.1 h; exact fits_nil
  | succ k ih =>
    intro h
    rw [← List.take_append_drop n y]
    exact fits_app (a := [.bytes n]) (fits_bytes (by simp; nlinarith)) (ih (by simp [h, mul_add]))
theorem tossing_ok {ch : Chan} {c : Coins} (key : c.key .early ≠ none) (n : ℕ) : ∃ y rnds, tossing O ch c (List.range' 1 n) = .ok (y, rnds) ∧
    y.length = 128 * n ∧ ∀ ι < n, (uncommit O ch.sid (ch.parties.number ch.place) (tossName (ι + 1)) ((y.drop (128 * ι)).take 128)
      (rnds.getD ι []) 64).isSome ∧ (rnds.getD ι []).length = 64 := by
  obtain ⟨k, ek⟩ := Option.ne_none_iff_exists'.1 key
  let draw (s : String) (ι : ℕ) := (O.prf k (purpose "draw") [ascii s, le 2 ι]).first 64
  let one (ι : ℕ) := commit O ch.sid (ch.parties.number ch.place) (tossName ι) (draw "piece" ι) (draw "toss-rnd" ι)
  have size ι : (one ι).length = 128 := by simp [one, commit_length, draw, first_length]
  refine ⟨(List.range' 1 n).flatMap one, (List.range' 1 n).map (draw "toss-rnd"), ?_, by simp [List.length_flatMap, size, mul_comm], fun ι h => ?_⟩
  · rw [tossing, mapM_ok (g := fun ι => (one ι, draw "toss-rnd" ι)) fun ι _ => by simp only [Coins.bytes, Coins.stream, ek]; rfl]
    simp only [ok_bind', List.flatMap_map, List.map_map]; rfl
  · have at' := flat_at (l := List.range' 1 n) one 128 size (a := ι + 1) (by simp; omega)
    have ix : (List.range' 1 n).idxOf (ι + 1) = ι := by
      have := (List.nodup_range' (s := 1) (n := n)).idxOf_getElem ι (by simpa using h)
      rwa [List.getElem_range', one_mul, add_comm] at this
    rw [ix] at at'
    rw [at', List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range', one_mul, add_comm 1]
    refine ⟨?_, first_length ..⟩
    have := uncommit_commit (O := O) ch.sid (ch.parties.number ch.place) (tossName (ι + 1)) (draw "piece" (ι + 1)) (draw "toss-rnd" (ι + 1))
    rw [show (draw "piece" (ι + 1)).length = 64 from first_length ..] at this
    exact this ▸ rfl
/-- Field 0 of l lists commitments that the strings rnds open. -/
def Opens (O : Calls) (ps : Parties) (sid : Bytes) (n : ℕ) (rnds : ℕ → List Bytes) (l : Landed) : Prop :=
  l.parties = ps ∧ (∃ f, l.fields[0]? = some f ∧ f.src = .signers) ∧ ∀ k ∈ ps.places .signers, ∀ ι < n,
    (uncommit O sid (ps.number k) (tossName (ι + 1)) (((l.entry 0 k).drop (128 * ι)).take 128) ((rnds k).getD ι []) 64).isSome ∧
      ((rnds k).getD ι []).length = 64
theorem Opens.toss {sid n rnds l} (h : Opens O ps sid n rnds l) {ι} (hι : ι < n) {l' : Landed}
    (e : ∀ k ∈ ps.places .signers, l'.entry 0 k = (rnds k).getD ι []) : ∃ t, toss O sid l 0 ι l' 0 (ι + 1) = .ok t := by
  obtain ⟨e1, ⟨f, e2, e3⟩, h⟩ := h
  rw [Wire.toss, e2, Option.map_some, Option.getD_some, e1, e3, check, if_pos]
  · exact ⟨_, rfl⟩
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  exact e k hk ▸ (h k hk ι hι).1

/-! ## Forms -/
theorem fine_plain {r : Route} {e : List Form} {a b} (hr : ∀ o h, r ≠ .products o h) (few : e.length ≤ 256) (sane : ∀ v ∈ e, v.Sane) :
    (plain r e a b).Fine ps := ⟨few, few, by simpa [plain] using sane, fun _ => rfl, fun o h e => absurd e (hr o h)⟩
theorem sane_bytes {n} (h : n ≤ 2 ^ 20) : (Form.bytes n).Sane := by simp [Form.Sane, Form.bytes]; omega
theorem formed_plain {r : Route} {e a b j x} (hr : r ≠ .handed) (h : Fits e x) : Formed ps j (plain r e a b) x := fun m => by
  simp only [plain] at m ⊢
  cases r <;> simp_all [Field.sent, Field.entryOf]
theorem formed_values {j} (v : List Fp) : Formed ps j (.values v.length) (packMod v) := formed_plain (r := .summed) nofun (fits_pack v)
variable (hE : E.Shaped ps)
include hE
theorem formed_engine {s d j} (old : ¬ ps.IsNew j) (h : E.Sends ps.signers.length s d) :
    List.Forall₂ (Formed ps j) (E.fields s ps.signers.length) d := by
  have shape := hE s
  unfold Engine.Sends at h
  generalize E.fields s ps.signers.length = fs at h shape
  induction h with
  | nil => exact .nil
  | @cons f x _ _ h _ ih =>
    refine .cons (fun m => ?_) (ih fun f hf => shape f (List.mem_cons_of_mem _ hf))
    rcases (shape f (List.mem_cons_self ..)).2.2 with e | e | ⟨e, -⟩ <;> simpa [e, Field.sent, Field.entryOf, m, old] using h
theorem hands_of {g : Gather} (par : g.parties = ps)
    (h : ∀ f ∈ g.fields, (∃ s, f ∈ E.fields s ps.signers.length) ∨ ∀ o h, f.route ≠ .products o h) :
    Hands g (E.handOut ps.signers.length g.products) := fun f hf o held e => by
  have shape f (hf : f ∈ g.fields) o held (e : f.route = .products o held) : o = E.shown.length ∧
      held = (List.range ps.signers.length).map (fun j => (E.held j ps.signers.length).length) ∧ ∃ v, f.entry = [v] ∧ 0 < v.count := by
    rcases h f hf with ⟨s, hs⟩ | no
    · rcases (hE s f hs).2.2 with r | r | ⟨r, v⟩ <;> rw [e] at r <;> cases r
      exact ⟨rfl, rfl, v⟩
    · exact absurd e (no _ _)
  obtain ⟨rfl, rfl, v, ev, -⟩ := shape f hf _ _ e
  have full : g.products ≠ [] := by
    unfold Gather.products
    generalize ex : List.findSome? _ _ = x
    cases x with
    | none =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      have := List.findSome?_eq_none_iff.1 ex (g.fields[i], i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
      simp [e, ev] at this
    | some y =>
      obtain ⟨⟨f', i⟩, m, ey⟩ := List.exists_of_findSome?_eq_some ex
      dsimp only at ey
      split at ey
      · rename_i r en
        obtain ⟨-, -, v', ev', pos⟩ := shape f' (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 m)) _ _ r
        cases ey; cases ev'.symm.trans en
        exact fun z => by simp [Gather.sum] at z; omega
      · cases ey
  simp [Engine.handOut, full]
theorem check_fine (r) : (∀ f ∈ Prep.checkFields E ps.signers.length r, f.Fine ps ∧
    ((∃ s, f ∈ E.fields s ps.signers.length) ∨ ∀ o h, f.route ≠ .products o h)) ∧ senders (Prep.checkFields E ps.signers.length r) ≠ .new := by
  have eng s : (∀ f ∈ E.fields s ps.signers.length, f.Fine ps ∧ ((∃ s, f ∈ E.fields s ps.signers.length) ∨ ∀ o h, f.route ≠ .products o h)) ∧
      senders (E.fields s ps.signers.length) ≠ .new := ⟨fun f hf => ⟨(hE s f hf).2.1, .inl ⟨s, hf⟩⟩, by
    have := hE s
    generalize E.fields s _ = fs at this
    cases fs with
    | nil => nofun
    | cons f fs => rw [senders, (this f (List.mem_cons_self ..)).1]; split_ifs <;> nofun⟩
  have one (t e a b) (h : ∀ v ∈ e, Form.Sane v) (few : e.length ≤ 256) (ne : a ≠ .new) : (∀ f ∈ [plain (.echo t) e a b], f.Fine ps ∧
      ((∃ s, f ∈ E.fields s ps.signers.length) ∨ ∀ o h, f.route ≠ .products o h)) ∧ senders [plain (.echo t) e a b] ≠ .new :=
    ⟨fun f hf => List.mem_singleton.1 hf ▸ ⟨fine_plain nofun few h, .inr nofun⟩, by simpa [senders, plain] using ne⟩
  unfold Prep.checkFields
  split
  exacts [one _ _ _ _ (by simpa using sane_bytes (by norm_num)) (by simp) nofun, eng _,
    one _ _ _ _ (by simpa using sane_bytes (by norm_num)) (by simp) nofun, eng _, one _ _ _ _ nofun (by simp) nofun]
omit hE
/-- What a signer holds before round r of the final check. -/
structure Before (O : Calls) (ps : Parties) (sid : Bytes) (n : ℕ) (rnds : ℕ → List Bytes) (j r : ℕ) (p : Prep ε) (c : Coins) : Prop where
  (listed : ∃ l, p.listed = some (l, 0) ∧ Opens O ps sid n rnds l) (mine : p.rnds = rnds j)
  (early : r ≤ 1 → c.key .early ≠ none) (engine : r ≤ 4 → p.engine ≠ none) (first : r = 3 → p.first ≠ none)
theorem coin_ok {ch : Chan} {n rnds} {p : Prep ε} (h : ∃ l, p.listed = some (l, 0) ∧ Opens O ps ch.sid n rnds l) {ι} (hι : ι < n) {l : Landed}
    (e : ∀ k ∈ ps.places .signers, l.entry 0 k = (rnds k).getD ι []) : ∃ t, p.coin O ch l (ι + 1) = .ok t := by
  obtain ⟨l₀, e₀, h⟩ := h
  rw [Prep.coin, e₀]; exact h.toss hι e
theorem draws_ok {ch : Chan} {c : Coins} (h : c.key .early ≠ none) : ∃ f, Prep.draws O ch c = .ok f := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 h
  simp only [Prep.draws, Coins.stream, e]; exact ⟨_, rfl⟩
include hE in
theorem final_party {A : Engine ε ω} (hA : A.Formed E ps.signers.length) {ch : Chan} {n rnds r} {p : Prep ε} {c w} {l : Landed} (hn : 3 ≤ n) (hr : r ≤ 4) (par : ch.parties = ps) (party : ch.party)
    (mem : ch.place ∈ ps.places .signers) (h : Before O ps ch.sid n rnds ch.place r p c)
    (e : (r = 1 ∨ r = 3) → ∀ k ∈ ps.places .signers, l.entry 0 k = (rnds k).getD ((r + 1) / 2) []) :
    (∃ a, p.finalCheck O A ch c l w r = .error a ∧ Tested a) ∨
    ∃ p' c' d, p.finalCheck O A ch c l w r = .ok (p', c', ⟨Prep.checkFields E ps.signers.length r, d⟩) ∧
      List.Forall₂ (Formed ps ch.place) (Prep.checkFields E ps.signers.length r) d ∧ Before O ps ch.sid n rnds ch.place (r + 1) p' c' ∧
      (r = 0 ∨ r = 2 → d.getD 0 [] = (rnds ch.place).getD ((r + 2) / 2) []) ∧ c'.key .dither = c.key .dither ∧ c'.key .check = c.key .check := by
  have old : ¬ ps.IsNew ch.place := by simpa [Parties.places, Parties.IsNew] using mem
  obtain ⟨l₀, e₀, op⟩ := h.listed
  have long ι (hι : ι < n) := (op.2.2 _ mem ι hι).2
  have full {s d} (h : E.Sends ps.signers.length s d) : withFirst (E.fields s ps.signers.length) d = ⟨E.fields s ps.signers.length, d⟩ := by
    simp [withFirst, h.length_eq]
  unfold Prep.finalCheck
  rw [par, show Prep.checkFields A = Prep.checkFields E by funext n r; unfold Prep.checkFields; rw [hA.fields]]
  interval_cases r <;> simp only [party, if_true, not_true, if_false, reduceIte, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, one_ne_zero, zero_ne_one,
    Nat.reduceEqDiff]
  · exact .inr ⟨_, _, _, rfl, .cons (formed_plain nofun (fits_bytes (h.mine ▸ long 1 (by omega)))) .nil,
      ⟨h.listed, h.mine, fun _ => h.early (by omega), fun _ => h.engine (by omega), nofun⟩, fun _ => h.mine ▸ rfl, rfl, rfl⟩
  · obtain ⟨t, et⟩ := coin_ok (ch := ch) h.listed (ι := 1) (by omega) (e (.inl rfl))
    obtain ⟨x, ex⟩ := Option.ne_none_iff_exists'.1 (h.engine (by omega))
    obtain ⟨f, ef⟩ := draws_ok (O := O) (ch := ch) (h.early le_rfl)
    rcases (hA.commit x t w f).or with ⟨a, ey, ta⟩ | ⟨y, ey, fit⟩ <;> simp only [et, ok_bind', ex, due, ef, ey, pure_ok]
    · exact .inl ⟨a, rfl, ta⟩
    exact .inr ⟨_, _, _, congrArg (fun r => Except.ok (_, _, r)) (full fit), formed_engine hE old fit,
      ⟨h.listed, h.mine, by omega, fun _ => nofun, nofun⟩, nofun, by simp [Coins.erase], by simp [Coins.erase]⟩
  · exact .inr ⟨_, _, _, rfl, .cons (formed_plain nofun (fits_bytes (h.mine ▸ long 2 (by omega)))) .nil,
      ⟨h.listed, h.mine, by omega, fun _ => h.engine (by omega), fun _ => nofun⟩, fun _ => h.mine ▸ rfl, rfl, rfl⟩
  · obtain ⟨t, et⟩ := coin_ok (ch := ch) h.listed (ι := 2) (by omega) (e (.inr rfl))
    obtain ⟨x, ex⟩ := Option.ne_none_iff_exists'.1 (h.engine (by omega))
    obtain ⟨f, ef⟩ := Option.ne_none_iff_exists'.1 (h.first rfl)
    rcases (hA.respond x f 0 t).or with ⟨a, ey, ta⟩ | ⟨y, ey, fit⟩ <;> simp only [et, ok_bind', ex, due, ef, ey, pure_ok]
    · exact .inl ⟨a, rfl, ta⟩
    exact .inr ⟨_, _, _, congrArg (fun r => Except.ok (_, _, r)) (full fit), formed_engine hE old fit,
      ⟨h.listed, h.mine, by omega, fun _ => nofun, nofun⟩, nofun, rfl, rfl⟩
  · obtain ⟨x, ex⟩ := Option.ne_none_iff_exists'.1 (h.engine le_rfl)
    rcases (hA.check x l 0).or with ⟨a, ey, ta⟩ | ⟨y, ey, -⟩ <;> simp only [ok_bind', ex, due, ey, pure_ok]
    · exact .inl ⟨a, rfl, ta⟩
    exact .inr ⟨_, _, _, rfl, .cons (formed_plain (e := []) nofun fits_nil) .nil, ⟨h.listed, h.mine, by omega, by omega, nofun⟩, nofun, rfl, rfl⟩
theorem final_coordinator {ch : Chan} {n rnds r} {p : Prep ε} {c w} {l : Landed} (hn : 3 ≤ n) (par : ch.parties = ps) (np : ¬ ch.party)
    (h : ∃ l, p.listed = some (l, 0) ∧ Opens O ps ch.sid n rnds l) (e : r = 1 → ∀ k ∈ ps.places .signers, l.entry 0 k = (rnds k).getD 1 []) :
    ∃ p' c' d, p.finalCheck O E ch c l w r = .ok (p', c', ⟨Prep.checkFields E ps.signers.length r, d⟩) ∧ p'.listed = p.listed := by
  unfold Prep.finalCheck
  rw [par]
  split_ifs with one
  · obtain ⟨t, et⟩ := coin_ok (ch := ch) h (ι := 1) (by omega) (e one)
    simp only [et, ok_bind', pure_ok]
    exact ⟨_, _, _, rfl, rfl⟩
  · exact ⟨_, _, _, rfl, rfl⟩

/-! ## The MAC check -/
/-- The commitment that a signer sends to its padded check share. -/
theorem start_ok {ch : Chan} {c : Coins} (key : c.key .check ≠ none) (a b : String) (δ : F) : ∃ rnd : Bytes, rnd.length = 64 ∧
    Checking.start O ch a b (some (c, δ)) = .ok (⟨b, some rnd⟩, ⟨[echo a [.bytes 81] .signers .signers],
      [commit O ch.sid (ch.parties.number ch.place) (ascii b) (packMod (ch.pad O "check" [ch.dg] (List.ofFn (coords δ)))) rnd]⟩) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 key
  simp only [Checking.start, Coins.bytes, Coins.stream, e]
  exact ⟨_, first_length .., rfl⟩
theorem pad_length {ch : Chan} {m s i} (v : List (ZMod m)) : (ch.pad O s i v).length = v.length := by simp [Chan.pad]
theorem share_length {ch : Chan} (dg) (δ : F) : (packMod (ch.pad O "check" [dg] (List.ofFn (coords δ)))).length = 17 := by
  rw [(fits_pack _).1, pad_length]; simp [len, Form.len, Form.mod, bitsOf_P]
theorem settle_eq {ch : ℕ → Chan} {dg sid b} {δ : ℕ → F} {rnd : ℕ → Bytes} {l₀ l : Landed} (same : Alike ps dg ch) (par : l.parties = ps)
    (h : ∀ k ∈ ps.places .signers, l₀.entry 0 k = commit O sid (ps.number k) (ascii b) (packMod ((ch k).pad O "check" [dg] (List.ofFn (coords (δ k)))))
      (rnd k) ∧ l.entry 0 k = rnd k) (r) :
    Checking.settle O ⟨b, some r⟩ sid l₀ l = check .MacCheck (((ps.places .signers).map δ).sum = 0) := by
  let x k := (ch k).pad O "check" [dg] (List.ofFn (coords (δ k)))
  have share k (hk : k ∈ ps.places .signers) : Checking.share O ⟨b, some r⟩ sid l₀ l k = some (coords.symm fun a => (x k).getD a 0) := by
    have len : (packMod (x k)).length = 17 := share_length dg (δ k)
    have fit := fits_pack (x k)
    rw [pad_length, List.length_ofFn] at fit
    rw [Checking.share, par, (h k hk).1, (h k hk).2, ← len, uncommit_commit]
    simp only [Option.bind_eq_bind, Option.bind_some, read_pack count_P]
    exact if_pos fit
  have sum : ((ps.places .signers).map fun k => coords.symm fun a : Fin 3 => (x k).getD a 0).sum = ((ps.places .signers).map δ).sum := by
    apply coords.injective
    have := total_pad (O := O) same "check" [dg] (n := 3) (v := fun k => List.ofFn (coords (δ k))) fun _ _ => List.length_ofFn
    funext a
    have := congrFun (List.ofFn_injective this) a
    have apply (S : List ℕ) (f : ℕ → F) : coords (S.map f).sum a = (S.map fun k => coords (f k) a).sum := by induction S <;> simp [*]
    rw [apply, apply]
    simp only [LinearEquiv.apply_symm_apply]
    refine this.trans (congrArg _ (List.map_congr_left fun k _ => ?_))
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rw [Checking.settle, if_neg nofun, par, List.map_congr_left share]
  dsimp only
  rw [check, if_pos (by simp), ok_bind', List.map_map]
  exact congrArg (fun z => check .MacCheck (z = 0)) sum
end Refine.MoulinUnaided.Wire.Run
