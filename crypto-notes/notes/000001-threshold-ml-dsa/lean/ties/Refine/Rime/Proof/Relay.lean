import Refine.Rime.Proof.TranscriptClose
import Rust.Rime.Funs.Keygen
/-! # The coordinator of key generation -/
noncomputable section
namespace Rime.Tie.Keygen
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Rime.Encoding hiding bytes_length bytes_inj
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length
set_option linter.unusedSectionVars false

/-- A call has one result, so claims on it that hold for each reading of its input hold together. -/
theorem spec_all {α ι : Type} {m : Result α} {P : ι → Prop} {Q : ι → α → Prop} (h0 : ∃ y, P y) (h : ∀ y, P y → m ⦃ Q y ⦄) :
    m ⦃ r => ∀ y, P y → Q y r ⦄ := by
  obtain ⟨y, hy⟩ := h0
  obtain ⟨r, rfl, -⟩ := spec_imp_exists (h y hy)
  exact (spec_ok _).2 fun z hz => (spec_ok _).1 (h z hz)
theorem sum_le {ι : Type} (l : List ι) (f : ι → ℕ) (c : ℕ) (h : ∀ j, f j ≤ c) : (l.map f).sum ≤ l.length * c := by
  simpa using List.sum_le_card_nsmul (l.map f) c fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact h j
theorem entry_at (v : List (alloc.vec.Vec U8)) {k : ℕ} (hk : k < (parties (G φ κ)).length) (hv : v.length = ρ.n) :
    entry v (parties (G φ κ)) (parties _)[k] = bytes (v[k]!).val := by
  have hk' : k < v.length := hv ▸ hk.trans_eq parties_len
  rw [entry, parties_nodup.idxOf_getElem k hk, getElem!_pos v k hk']; simp [owned, hk']
theorem owned_entries (v : List (alloc.vec.Vec U8)) (hv : v.length = ρ.n) : owned v = (parties (G φ κ)).map (entry v (parties _)) :=
  List.ext_getElem (by rw [owned_length, List.length_map, parties_len, hv]) fun k h1 h2 => by
    rw [List.getElem_map, entry_at v _ hv, getElem!_pos v k (by simpa [owned] using h1)]; simp [owned]
theorem exists_heard (t : Board φ κ) (ht : t.round ≤ 4) (m : Party (G φ κ) → Bytes) (h : ∀ j, (messageLens t.round j).sum = (m j).length) :
    ∃ y, ∀ j, t.Takes j y (m j) := by
  choose y hy using fun j => exists_takes t ht j (m j) (h j)
  cases t with
  | one =>
    choose e he using fun j => show ∃ e, y j = .one e by have := hy j; cases hj : y j <;> simp_all [Board.Takes]
    exact ⟨.one fun j => e j j, fun j => by have := hy j; rw [he] at this; exact this⟩
  | two =>
    choose e he using fun j => show ∃ e, y j = .two e by have := hy j; cases hj : y j <;> simp_all [Board.Takes]
    exact ⟨.two fun j => e j j, fun j => by have := hy j; rw [he] at this; exact this⟩
  | three =>
    choose e x he using fun j => show ∃ e x, y j = .three e x by have := hy j; cases hj : y j <;> simp_all [Board.Takes]
    exact ⟨.three (fun j => e j j) fun j => x j j, fun j => by have := hy j; rw [he] at this; exact this⟩
  | four =>
    choose e he using fun j => show ∃ e, y j = .four e by have := hy j; cases hj : y j <;> simp_all [Board.Takes]
    exact ⟨.four fun j => e j j, fun j => by have := hy j; rw [he] at this; exact this⟩
  | five => simp [Board.round] at ht
theorem takes_facts {t : Board φ κ} {j y b} (h : t.Takes j y b) : t.round = y.round ∧ Shaped j (y.entry j) := by
  cases t <;> cases y <;> simp only [Board.Takes] at h
  exacts [⟨rfl, h.1⟩, ⟨rfl, trivial⟩, ⟨rfl, h.1⟩, ⟨rfl, h.1⟩]

section
variable {x : keygen.Relay} (hr : IsRow x.run.d.row ρ)
include hr
theorem messageLens_le (k : ℕ) (j : Party (G φ κ)) : (messageLens k j).sum ≤ 2 ^ 16 := by
  have := listedLen_le hr k j; have := small hr j j
  have := sum_le (if k = 3 then above j else []) (parcelLen j) _ (parcelLen_le hr j)
  have : (if k = 3 then above j else []).length ≤ 5 := by split; omega; simp
  rw [messageLens, List.sum_cons]; nlinarith
theorem messageWire_le (k : ℕ) (j : Party (G φ κ)) : (messageWire k j).sum ≤ 2 ^ 16 := by
  have := wireLen_le hr k j; have := small hr j j
  have := sum_le (if k = 3 then above j else []) (parcelLen j) _ (parcelLen_le hr j)
  have : (if k = 3 then above j else []).length ≤ 5 := by split; omega; simp
  rw [messageWire, List.sum_cons]; nlinarith
theorem read_spec {a : U16} {j : Party (G φ κ)} (ha : IsParty a j) (b : Slice U8) : keygen.Relay.read x a b ⦃ r =>
    if (messageWire x.run.round.val j).sum = b.val.length then Gives r fun v => owned v.val = cuts (messageWire x.run.round.val j) (bytes b.val)
    else r = .Err .Nobody ⦄ := by
  unfold keygen.Relay.read keygen.Relay.put_sent_lens keygen.Relay.put_sent_lens_loop
  have := small hr j j; have := usize_big; have hn := hr.n; have ha' : a.val = j.val + 1 := ha
  refine spec_bind (listed_len_spec hr ha) fun n hn' => ?_
  step as ⟨v, hv⟩
  have he : keygen.Relay.receivers x a ⦃ e => e.val = a.val + 1 + (if x.run.round.val = 3 then above j else []).length ⦄ := by
    unfold keygen.Relay.receivers
    split_ifs with c1 c2 c2
    · step*
    · exact absurd (congrArg UScalar.val c1) c2
    · exact absurd (UScalar.eq_of_val_eq c2) c1
    · step*
  refine spec_bind he fun e he => ?_
  step as ⟨c, hc⟩
  refine spec_bind (push_loop steps16 (fun y : alloc.vec.Vec Usize => nats y.val) (if x.run.round.val = 3 then above j else []) (parcelLen j)
    _ _ _ _ (by omega) ?_ ?_) fun l hl => ?_
  · intro i it it' y k hk e1 e' hy
    unfold keygen.Relay.put_sent_lens_loop.body keygen.Relay.sent_len
    simp only [e', bind_tc_ok]
    have h3 : x.run.round.val = 3 := by by_contra c; simp [c] at hk
    simp only [h3, if_true] at hk hy ⊢
    refine spec_bind (private_len_spec hr ha (j := (above j)[k]) (by rw [IsParty, above_val]; omega)) fun z hz => ?_
    simp [hv] at hy
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, nats, hz]⟩
  · intro it it' y e'
    unfold keygen.Relay.put_sent_lens_loop.body
    simp [e']
  have hl' : nats (alloc.vec.Vec.deref l).val = messageWire x.run.round.val j := by rw [deref_val, hl, hv]; simp [nats, hn', messageWire]
  have := messageWire_le hr x.run.round.val j
  have := split_spec b (alloc.vec.Vec.deref l) .Nobody (by rw [hl']; omega)
  rwa [hl'] at this
theorem read_all_spec (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = ρ.n) : keygen.Relay.read_all x v ⦃ failed out =>
    failed.val = leastIn (parties (G φ κ)) (fun j => (messageWire x.run.round.val j).sum ≠ (entry v.val (parties _) j).length) ∧
    (failed.val = 0 → out.val.map (owned ·.val) = (parties (G φ κ)).map fun j => cuts (messageWire x.run.round.val j) (entry v.val (parties _) j)) ⦄ := by
  unfold keygen.Relay.read_all keygen.Relay.read_all_loop
  have := hr.sizes; have := usize_big
  refine list_loop stepsSize (parties (G φ κ)).length _ (fun k (s : U16 × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8))) =>
    s.1.val = leastIn ((parties (G φ κ)).take k) (fun j => (messageWire x.run.round.val j).sum ≠ (entry v.val (parties _) j).length) ∧
    s.2.val.length ≤ k ∧ (s.1.val = 0 → s.2.val.map (owned ·.val) =
      ((parties (G φ κ)).take k).map fun j => cuts (messageWire x.run.round.val j) (entry v.val (parties _) j))) _ _ _ _
    (by simp [hv]) (by simp [leastIn]) ?_ ?_
  · rintro a it it' ⟨f, out⟩ k hk e1 e' ⟨h1, h2, h3⟩
    obtain rfl : k = a.val := by simpa using e1.symm
    unfold keygen.Relay.read_all_loop.body
    simp only [e', bind_tc_ok, lift]
    dsimp only at h1 h2 h3
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    have := cast16 a (by omega)
    step as ⟨b, hb⟩
    refine spec_bind (slice_index v a (by omega)) fun y hy => ?_
    refine spec_bind (read_spec hr (party_at a b hk (by omega)) _) fun r hr' => ?_
    have he : entry v.val (parties (G φ κ)) (parties _)[a.val] = bytes y.val := by rw [entry_at _ hk hv, hy]
    rw [deref_val] at hr'
    split_ifs at hr' with c
    · obtain ⟨w, rfl, hw⟩ := hr'
      step as ⟨o, ho⟩
      refine ⟨_, rfl, ?_, by simp [ho]; omega, fun h0 => ?_⟩
      · rw [leastIn_take _ _ hk, if_neg fun d => d.2 (by rw [he, Rust.bytes_length, c]), h1]
      · rw [ho, List.map_append, h3 h0, List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton, List.map_singleton, hw, he]
    · subst hr'
      step as ⟨b', hb'⟩
      step as ⟨w, hw⟩
      have e2 : w.val = leastIn ((parties (G φ κ)).take (a.val + 1))
          (fun j => (messageWire x.run.round.val j).sum ≠ (entry v.val (parties _) j).length) := by
        rw [leastIn_take _ _ hk, ← h1, rising_parties _ hk]
        rw [hw, he, Rust.bytes_length]
        split_ifs <;> simp_all
      refine ⟨_, rfl, e2, Nat.le_succ_of_le h2, fun h0 => ?_⟩
      dsimp only at h0
      rw [hw] at h0
      split_ifs at h0 with d <;> omega
  · rintro it it' ⟨f, out⟩ e' ⟨h1, -, h3⟩
    unfold keygen.Relay.read_all_loop.body
    simp only [e', bind_tc_ok]
    rw [List.take_length] at h1 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h3⟩
end

section
variable (hn : ρ.n ≤ 5) (parts : Slice (alloc.vec.Vec (alloc.vec.Vec U8))) {y : Heard φ κ}
  (h : parts.val.map (owned ·.val) = (parties (G φ κ)).map fun j => y.listed j :: y.parcels j)
include hn h
theorem parts_get {k : ℕ} (hk : k < (parties (G φ κ)).length) :
    k < parts.val.length ∧ owned (parts.val[k]!).val = y.listed (parties _)[k] :: y.parcels (parties _)[k] := by
  have hl : parts.val.length = (parties (G φ κ)).length := by simpa using congrArg List.length h
  exact ⟨hl ▸ hk, by rw [getElem!_pos _ k (hl ▸ hk)]; exact map_get h _ hk⟩
theorem heads_spec : keygen.heads parts ⦃ r => owned r.val = (parties _).map y.listed ⦄ := by
  unfold keygen.heads keygen.heads_loop
  have := usize_big
  have hl : parts.val.length = (parties (G φ κ)).length := by simpa using congrArg List.length h
  refine spec_mono (push_loop stepsSize (fun x : alloc.vec.Vec (alloc.vec.Vec U8) => owned x.val) (parties (G φ κ)) y.listed
    _ _ _ _ (by simp [hl]) ?_ ?_) fun r h => by simpa [owned] using h
  · intro a it it' x k hk e1 e' hx
    obtain rfl : k = a.val := by simpa using e1.symm
    unfold keygen.heads_loop.body
    simp only [e', bind_tc_ok, vec_clone]
    obtain ⟨h1, h2⟩ := parts_get hn parts h hk
    refine spec_bind (slice_index parts a h1) fun v hv => ?_
    have h3 := congrArg List.length h2
    rw [owned_length, ← hv, List.length_cons] at h3
    step as ⟨w, hw⟩
    simp [owned] at hx
    step as ⟨o, ho⟩
    have := congrArg (·[0]?) h2
    simp only [← hv, owned, List.getElem?_map, List.getElem?_eq_getElem (show 0 < v.val.length by omega), Option.map_some,
      List.getElem?_cons_zero, Option.some.injEq] at this
    exact ⟨_, rfl, by simp [ho, owned, hw, this]⟩
  · intro it it' x e'
    unfold keygen.heads_loop.body
    simp [e']
theorem reply_to_spec (all : Slice U8) (i : Party (G φ κ)) (a : Usize) (ha : a.val = if y.round = 3 then i.val else 0)
    (hl : all.val.length + (Reply.parcels i (y.reply i)).flatten.length ≤ Usize.max) :
    keygen.reply_to all parts a ⦃ r => bytes r.val = bytes all.val ++ (Reply.parcels i (y.reply i)).flatten ⦄ := by
  unfold keygen.reply_to keygen.reply_to_loop
  step as ⟨o, ho⟩
  have hp : (Reply.parcels i (y.reply i)).length = a.val := by rw [ha]; cases y <;> simp [Heard.round, Heard.reply, Reply.parcels]
  refine spec_mono (grow_loop stepsSize (fun x : alloc.vec.Vec U8 => bytes x.val) (Reply.parcels i (y.reply i)) id
    _ _ _ _ (by simp [hp]) ?_ ?_) fun r h => by simpa [ho] using h
  · intro m it it' x k hk e1 e' hx
    obtain rfl : k = m.val := by simpa using e1.symm
    unfold keygen.reply_to_loop.body
    simp only [e', bind_tc_ok]
    cases y with
    | three e z =>
      have ha' : a.val = i.val := ha
      have hi : i.val < ρ.n := i.2
      have hm : m.val < (parties (G φ κ)).length := by rw [parties_len]; omega
      obtain ⟨h1, h2⟩ := parts_get hn parts h hm
      have hj := rising_parties _ hm
      have hb : (below i)[m.val]'(by simp; omega) = (parties _)[m.val] := Fin.ext (by rw [hj]; exact rising_below i _ _)
      refine spec_bind (slice_index parts m h1) fun v hv => ?_
      step as ⟨d, hd⟩
      have h4 := congrArg (·[d.val]?) h2
      have h9 := above_get (parties (G φ κ))[m.val] i (by rw [Fin.lt_def]; omega)
      rw [hj] at h9
      rw [← hv, owned, List.getElem?_map] at h4
      conv at h4 => rhs; rw [show d.val = i.val - m.val - 1 + 1 by omega, List.getElem?_cons_succ, Heard.parcels, List.getElem?_map, h9]
      obtain ⟨u, h5, h6⟩ := Option.map_eq_some_iff.1 h4
      obtain ⟨h7, rfl⟩ := List.getElem?_eq_some_iff.1 h5
      step as ⟨w, hw⟩
      have h8 : bytes (alloc.vec.Vec.deref w).val = (Reply.parcels i (Heard.reply (.three e z) i))[m.val] := by
        simp only [deref_val, hw, h6, Heard.reply, Reply.parcels, List.getElem_map, hb]
      have := length_of h8
      simp only [id, Rust.bytes_length, ho, List.flatMap_id] at hx
      step as ⟨r, hr⟩
      exact ⟨_, rfl, by rw [hr, bytes_append, h8]; rfl⟩
    | _ => simp [Heard.reply, Reply.parcels] at hk
  · intro it it' x e'
    unfold keygen.reply_to_loop.body
    simp [e']
theorem replies_spec (all : Slice U8) (c : Usize) (hc : c.val = if y.round = 3 then 1 else 0)
    (hl : ∀ i, all.val.length + (Reply.parcels i (y.reply i)).flatten.length ≤ Usize.max) : keygen.replies all parts c
      ⦃ r => owned r.val = (parties _).map fun i => bytes all.val ++ (Reply.parcels i (y.reply i)).flatten ⦄ := by
  unfold keygen.replies keygen.replies_loop
  have := usize_big
  have hl' : parts.val.length = (parties (G φ κ)).length := by simpa using congrArg List.length h
  refine spec_mono (push_loop stepsSize (fun x : alloc.vec.Vec (alloc.vec.Vec U8) => owned x.val) (parties (G φ κ))
    (fun i => bytes all.val ++ (Reply.parcels i (y.reply i)).flatten) _ _ _ _ (by simp [hl']) ?_ ?_) fun r h => by simpa [owned] using h
  · intro a it it' x k hk e1 e' hx
    obtain rfl : k = a.val := by simpa using e1.symm
    unfold keygen.replies_loop.body
    simp only [e', bind_tc_ok]
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    have : a.val * c.val ≤ 5 := by rw [hc]; split <;> omega
    step as ⟨n, hn'⟩
    refine spec_bind (reply_to_spec hn parts h all (parties _)[a.val] n (by rw [hn', hc, rising_parties _ hk]; split <;> simp) (hl _))
      fun v hv => ?_
    simp [owned] at hx
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, owned, hv]⟩
  · intro it it' x e'
    unfold keygen.replies_loop.body
    simp [e']
end

variable (hX : Computes φ O)
include hX
theorem relay_new (hρ : ρ ∈ served) (hp : Names p) (d : Slice U8) (h : bytes d.val = paramsBytes (wire φ κ) p) :
    keygen.Relay.new d ⦃ r => Gives r fun x => IsBoard O p x.run .one ⦄ := by
  unfold keygen.Relay.new
  refine spec_bind (read_desc hX hρ hp d h) ?_
  rintro _ ⟨x, rfl, hx⟩
  simp only [branch_ok, bind_tc_ok]
  exact spec_bind (new_board hx) fun t ht => (spec_ok _).2 ⟨_, rfl, ht⟩
theorem relay_round (x : keygen.Relay) (t : Board φ κ) (v : Slice (alloc.vec.Vec U8)) (h : IsBoard O p x.run t)
    (hb : t.round ≤ 4 → Bare t.round) :
    keygen.Relay.round x v ⦃ r x' => if v.length ≠ ρ.n ∨ ¬ t.round ≤ 4 then Refuses r .refused ∧ IsBoard O p x'.run t else
      (∀ w ∈ unnamed (parties _) fun j => ∀ y, ¬ t.Takes j y (entry v.val (parties _) j), Refuses r w ∧ IsBoard O p x'.run t) ∧
      ∀ y, (∀ j, t.Takes j y (entry v.val (parties _) j)) → match t.close O p y with
        | .error w => Refuses r w ∧ IsBoard O p x'.run t
        | .ok t' => Gives r (fun out => Each out.val (parties _) fun i => replyBytes i (y.reply i)) ∧ IsBoard O p x'.run t' ⦄ := by
  have hr := h.desc.row; have hn := hr.n; have hk := h.round; have := hr.sizes; have := usize_big
  by_cases c : v.length ≠ ρ.n ∨ ¬ t.round ≤ 4
  · simp only [if_pos c]
    unfold keygen.Relay.round
    step as ⟨n, hn'⟩
    split_ifs with c1 c2
    · exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
    · exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
    · exfalso; scalar_tac
  simp only [if_neg c]
  rw [not_or, not_not, not_not] at c
  obtain ⟨c1, c2⟩ := c
  have ra := read_all_spec (φ := φ) (κ := κ) hr v c1
  rw [messageWire_eq (hk ▸ hb c2)] at ra
  have hf : (fun j => ∀ y, ¬ t.Takes j y (entry v.val (parties (G φ κ)) j)) =
      fun j => (messageLens x.run.round.val j).sum ≠ (entry v.val (parties _) j).length := funext fun j => propext (by
    rw [hk]; exact ⟨fun a b => let ⟨y, hy⟩ := exists_takes t c2 j _ b; a y hy, fun a y hy => a hy.cuts.1⟩)
  rw [hf]
  cases hw : unnamed (parties (G φ κ)) fun j => (messageLens x.run.round.val j).sum ≠ (entry v.val (parties _) j).length with
  | some w =>
    unfold keygen.Relay.round
    step as ⟨n, hn'⟩
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    refine spec_bind ra ?_
    rintro ⟨f, parts⟩ ⟨h1, -⟩
    refine spec_bind (require_spec f _ _ h1) fun r hr' => ?_
    rw [hw] at hr'
    obtain ⟨e, rfl, he⟩ := hr'
    simp only [branch_err, bind_tc_ok, residual_err]
    refine (spec_ok _).2 ⟨fun w' hw' => ⟨⟨e, rfl, he.trans (Option.some.inj hw')⟩, h⟩, fun y hy => ?_⟩
    rw [unnamed_none.2 fun j _ => not_not.2 (hk ▸ (hy j).cuts.1)] at hw; cases hw
  | none =>
    refine spec_mono (spec_all (exists_heard t c2 _ fun j => hk ▸ not_not.1 (unnamed_none.1 hw j (mem_parties j))) (Q := fun y r =>
      match t.close O p y with
        | .error w => Refuses r.1 w ∧ IsBoard O p r.2.run t
        | .ok t' => Gives r.1 (fun out => Each out.val (parties _) fun i => replyBytes i (y.reply i)) ∧ IsBoard O p r.2.run t') ?_)
      fun r hr => ⟨by simp, hr⟩
    intro y hy
    unfold keygen.Relay.round
    step as ⟨n, hn'⟩
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    refine spec_bind ra ?_
    rintro ⟨f, parts⟩ ⟨h1, h2⟩
    refine spec_bind (require_spec f _ _ h1) fun r hr' => ?_
    rw [hw] at hr'
    obtain rfl : r = .Ok () := hr'
    have h0 : f.val = 0 := by rw [h1, leastIn, List.find?_eq_none.2 fun j hj => by simpa using unnamed_none.1 hw j hj]; rfl
    have h3 : (alloc.vec.Vec.deref parts).val.map (owned ·.val) = (parties (G φ κ)).map fun j => y.listed j :: y.parcels j := by
      rw [deref_val, h2 h0, hk]; exact List.map_congr_left fun j _ => (hy j).cuts.2
    have hy0 := (takes_facts (hy ⟨0, by show 0 < ρ.n; omega⟩)).1
    have hL : ∀ j, (y.listed j).length ≤ 2 ^ 16 ∧ ∀ z ∈ y.parcels j, z.length ≤ 2 ^ 16 := fun j => by
      have a := messageLens_le hr t.round j
      have b := cuts_lengths _ _ (hy j).cuts.1.le
      rw [(hy j).cuts.2] at b
      rw [← b, List.map_cons, List.sum_cons] at a
      exact ⟨by omega, fun z hz => (List.single_le_sum (by simp) _ (List.mem_map_of_mem hz)).trans (by omega)⟩
    simp only [branch_ok, bind_tc_ok, lift]
    refine spec_bind (heads_spec (by omega) _ h3) fun pub hpub => ?_
    have hpub' : owned (alloc.vec.Vec.deref pub).val = _ := (congrArg owned (deref_val pub)).trans hpub
    have hA : ((parties (G φ κ)).map y.listed).flatten.length ≤ 5 * 2 ^ 16 := by
      rw [List.length_flatten, List.map_map]
      exact (sum_le _ _ _ fun j => (hL j).1).trans (by simp; omega)
    refine spec_bind (concat_spec _ (by rw [hpub']; omega)) fun all hall => ?_
    rw [hpub'] at hall
    refine spec_bind (replies_spec (by omega) _ h3 _ _ (by
      rw [← hy0, ← hk, core.convert.num.FromUsizeBool.from]; split_ifs <;> simp_all [UScalar.eq_equiv]) fun i => ?_) fun out hout => ?_
    · have : (Reply.parcels i (y.reply i)).flatten.length ≤ 5 * 2 ^ 16 := by
        cases y with
        | three e z =>
          rw [List.length_flatten, Heard.reply, Reply.parcels, List.map_map]
          refine (List.sum_le_card_nsmul _ (2 ^ 16) fun _ hm => ?_).trans (by have : i.val < ρ.n := i.2; simp; omega)
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
          have := (hL j).2 (parcelBytes (z j i)) (List.mem_map_of_mem (f := fun l => parcelBytes (z j l)) ((mem_above ..).2 ((mem_below ..).1 hj)))
          rw [Function.comp]; omega
        | _ => simp [Heard.reply, Reply.parcels]
      rw [deref_val, length_of hall]; omega
    refine spec_bind (all_listed_spec hr _ (hk.trans hy0) hpub' fun j => (takes_facts (hy j)).2) fun l hl => ?_
    refine spec_bind (close_spec hX h l hy0 (hy0 ▸ hb c2) hl) ?_
    rintro ⟨r, t'⟩ hc
    cases hb : t.close O p y with
    | error w =>
      rw [hb] at hc
      obtain ⟨⟨e, rfl, he⟩, rfl⟩ := hc
      simp only [uncurry, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨⟨e, rfl, he⟩, h⟩
    | ok b' =>
      rw [hb] at hc
      obtain ⟨rfl, h4, -⟩ := hc
      simp only [uncurry, branch_ok, bind_tc_ok, spec_ok]
      refine ⟨⟨_, rfl, hout.trans (List.map_congr_left fun i _ => ?_)⟩, h4⟩
      rw [deref_val, hall, reply_flatten, List.flatten_append]
      cases y <;> rfl
omit hX in
theorem cert_read {j : Party (G φ κ)} {b : Bytes} (h : b.length = 32 * secretLength j + 64 + 4627) :
    ∃ s : Box × B 4627, s.1.1.length = 32 * secretLength j ∧ certBytes s = b := by
  refine ⟨((b.take (32 * secretLength j), fix 64 (b.drop (32 * secretLength j))), fix 4627 (b.drop (32 * secretLength j + 64))),
    by simp; omega, ?_⟩
  simp only [certBytes, boxBytes]
  rw [bytes_fix _ (by simp; omega), bytes_fix_self _ (by simp; omega), ← List.take_add, List.take_append_drop]
omit hX in
theorem cert_length {s : Box × B 4627} : (certBytes s).length = s.1.1.length + 64 + 4627 := by simp [certBytes, boxBytes]
omit hX in
theorem cert_inj {s s' : Box × B 4627} (h : certBytes s = certBytes s') : s = s' := by
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
  obtain ⟨h3, h4⟩ := List.append_inj' h1 (by simp)
  exact Prod.ext (Prod.ext h3 (inj_B.1 h4)) (inj_B.1 h2)
omit hX in
theorem secret_small {row : params.Row} (hr : IsRow row ρ) (j : Party (G φ κ)) : secretLength j ≤ 11 := by
  have := small hr j j
  show 1 + (ρ.n - 1) + (held j).length ≤ 11; omega
theorem certifies_spec {x : keygen.Relay} (hd : IsDesc O x.run.d p) (gid : Array U8 64#usize) {vw pub} (hg : dig gid = keyNameAt O p vw pub)
    {a : U16} {j : Party (G φ κ)} (ha : IsParty a j) (c : Slice U8) :
    keygen.Relay.certifies x gid a c ⦃ r => r = true ↔ ¬ ∀ s, ¬ Certifies O p vw pub j s (bytes c.val) ⦄ := by
  unfold keygen.Relay.certifies
  have := secret_small hd.row j; have := usize_big; have := signature_val
  refine spec_bind (secret_len_row hd.row j) fun n hn => ?_
  step as ⟨m, hm⟩
  step as ⟨k, hk⟩
  split_ifs with c1
  swap
  · refine (spec_ok _).2 (iff_of_false (by simp) (not_not.2 fun s hs => c1 (UScalar.eq_of_val_eq ?_)))
    rw [Slice.len_val, Slice.length, length_of hs.2.1.symm, cert_length, hs.1]; omega
  have c2 : c.val.length = 32 * secretLength j + 64 + 4627 := by have := congrArg UScalar.val c1; simp at this; omega
  obtain ⟨s, h1, h2⟩ := cert_read (j := j) (b := bytes c.val) (by simpa using c2)
  refine spec_bind (key_desc hd ha) fun vk hvk => ?_
  simp only [lift, bind_tc_ok]
  have hb : (boxBytes s.1).length = m.val := by simp [boxBytes]; omega
  step as ⟨s2, hs2, _⟩
  have e2 : bytes s2.val = boxBytes s.1 := by
    rw [hs2, List.slice, List.drop_zero, Nat.sub_zero, bytes_take, ← h2, certBytes, List.take_left' hb]
  refine spec_bind (certified_at hX gid ha s2 e2 (by rw [length_of e2]; omega)) fun g hg' => ?_
  step as ⟨s4, hs4, _⟩
  have e4 : bytes s4.val = s.2.bytes := by rw [hs4, bytes_drop, ← h2, certBytes, List.drop_left' hb]
  refine spec_mono (verify_as hX "certify" _ _ _ _ (by decide) (by decide)) fun r hr => ?_
  rw [hr, fixed_of hvk, fixed_of e4, dig_slice, hg', hg, slice_length hvk, slice_length e4]
  push Not
  exact ⟨fun h => ⟨s, h1, h2, h.2.2⟩, fun ⟨s', h⟩ => ⟨rfl, rfl, cert_inj (h.2.1.trans h2.symm) ▸ h.2.2⟩⟩
theorem uncertified_spec {x : keygen.Relay} (hd : IsDesc O x.run.d p) (gid : Array U8 64#usize) {vw pub} (hg : dig gid = keyNameAt O p vw pub)
    (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = ρ.n) : keygen.Relay.uncertified x gid v
      ⦃ r => r.val = leastIn (parties _) fun j => ∀ s, ¬ Certifies O p vw pub j s (entry v.val (parties _) j) ⦄ := by
  unfold keygen.Relay.uncertified keygen.Relay.uncertified_loop
  have := hd.row.sizes
  refine first_loop _ _ _ _ ((Slice.len_val _).trans (hv.trans parties_len.symm)) ?_ ?_
  · intro a it it' y hk e'
    unfold keygen.Relay.uncertified_loop.body
    simp only [e', bind_tc_ok, lift]
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    have := cast16 a (by omega)
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    refine spec_bind (slice_index v a (by omega)) fun z hz => ?_
    refine spec_bind (certifies_spec hX hd gid hg (party_at a c hk (by omega)) _) fun u hu => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [rising_parties _ hk]
    exact first_turn hw (by rw [hu, entry_at _ hk hv, deref_val, hz]) (by omega)
  · intro it it' y e'
    unfold keygen.Relay.uncertified_loop.body
    simp [e']
omit hX in
theorem public_small {row : params.Row} (hr : IsRow row ρ) {P : Public (G φ κ)} (h : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) :
    (publicBytes (wire φ κ) P).length ≤ 2 ^ 16 := by
  have := hr.sizes
  have h1 := sum_le (parties (G φ κ)) (fun j => (idsBytes (wire φ κ) (P.ids j).1 (P.ids j).2.1 (P.ids j).2.2).length) 384 fun j => by
    obtain ⟨a, b⟩ := listed_iff.1 (h j)
    have := small hr j j
    simp only [idsBytes, b, Option.elim, List.append_nil, List.length_append, length_B, digs_length, a]; omega
  have h2 := pieceSets_le (G := G φ κ) this.2.2
  rw [parties_len] at h1
  rw [publicBytes, List.length_append, List.length_append, List.length_append, List.length_flatMap, ← List.flatMap_map,
    flatMap_wide_length, List.length_map, length_B, length_B]
  omega
omit hX in
theorem params_small {d : describe.Description} (hd : IsDesc O d p) : (paramsBytes (wire φ κ) p).length ≤ 2 ^ 14 := by
  have := hd.row.sizes; have := hd.names.1
  have h1 := sum_le (parties (G φ κ)) (fun j => (B.bytes (n := 2592) (p.keys j)).length) 2592 fun j => (length_B _).le
  rw [parties_len] at h1
  have a : ((attempts ρ).elim [] le16).length ≤ 2 := by rw [attempt_length]; split <;> omega
  simp only [paramsBytes, Wire.attemptBytes, List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
  omega
theorem relay_finish (x : keygen.Relay) (t : Board φ κ) (v : Slice (alloc.vec.Vec U8)) (h : IsBoard O p x.run t) :
    keygen.Relay.finish x v ⦃ r => match t with
    | .five vw pub => if v.length ≠ ρ.n then Refuses r .refused else
      (∀ w ∈ unnamed (parties _) fun j => ∀ s, ¬ Certifies O p vw pub j s (entry v.val (parties _) j), Refuses r w) ∧
      ∀ s, (∀ j, Certifies O p vw pub j (s j) (entry v.val (parties _) j)) →
        Gives r fun out => bytes out.val = recordBytes p ⟨vw, pub, s⟩
    | _ => Refuses r .refused ⦄ := by
  unfold keygen.Relay.finish
  obtain ⟨hd, hk, -, hs⟩ := h
  have hn := hd.row.n; have := hd.row.sizes; have := usize_big
  step as ⟨n, hn'⟩
  by_cases c1 : (v.len != n) = true
  · rw [if_pos c1]
    have : v.length ≠ ρ.n := by scalar_tac
    refine (spec_ok _).2 ?_
    cases t <;> simp only [this, ne_eq, not_false_eq_true, if_true] <;> exact ⟨_, rfl, rfl⟩
  rw [if_neg c1]
  by_cases c2 : (x.run.round != 5#u16) = true
  · rw [if_pos c2]
    refine (spec_ok _).2 ?_
    cases t <;> first | exact ⟨_, rfl, rfl⟩ | (simp only [Board.round] at hk; exfalso; scalar_tac)
  rw [if_neg c2]
  have c3 : v.length = ρ.n := by scalar_tac
  obtain ⟨vw, pub, rfl⟩ : ∃ vw pub, t = .five vw pub := by
    cases t <;> first | exact ⟨_, _, rfl⟩ | (simp only [Board.round] at hk; exfalso; scalar_tac)
  obtain ⟨h1, h2, h3⟩ := hs
  have l1 := public_small hd.row h3; have l2 := params_small hd
  have l3 := length_of h2; have l4 := length_of hd.bytes
  simp only [c3, ne_eq, not_true_eq_false, if_false]
  refine spec_bind (view_spec h1) fun a ha => ?_
  refine spec_bind (key_name_at hX _ a _ ((congrArg bytes (deref_val _)).trans h2) (by rw [deref_val]; omega)) fun gid hg => ?_
  rw [hd.pid, ha] at hg
  refine spec_bind (uncertified_spec hX hd gid hg v c3) fun f hf => spec_bind (require_spec f _ _ hf) fun r hr => ?_
  cases hw : unnamed (parties (G φ κ)) fun j => ∀ s, ¬ Certifies O p vw pub j s (entry v.val (parties _) j) with
  | some w =>
    rw [hw] at hr
    obtain ⟨e, rfl, he⟩ := hr
    simp only [branch_err, bind_tc_ok, residual_err]
    refine (spec_ok _).2 ⟨fun w' hw' => ⟨e, rfl, he.trans (Option.some.inj hw')⟩, fun s hs => ?_⟩
    rw [unnamed_none.2 fun j _ c => c _ (hs j)] at hw; cases hw
  | none =>
    rw [hw] at hr
    obtain rfl : r = .Ok () := hr
    have l5 : (owned v.val).flatten.length ≤ 5 * 2 ^ 13 := by
      rw [owned_entries (φ := φ) (κ := κ) _ c3, List.length_flatten, List.map_map]
      refine (sum_le _ _ (2 ^ 13) fun j => ?_).trans (by rw [parties_len]; omega)
      obtain ⟨s, hs⟩ := Classical.not_forall_not.1 (unnamed_none.1 hw j (mem_parties j))
      have := secret_small hd.row j
      rw [Function.comp, ← hs.2.1, cert_length, hs.1]; omega
    simp only [branch_ok, bind_tc_ok, lift]
    step as ⟨d0, e0⟩
    · simp; omega
    refine spec_bind (view_spec h1) fun a2 ha2 => ?_
    have m0 : d0.val.length = 4 + x.run.d.bytes.val.length := by simp [e0]
    step as ⟨d1, e1⟩
    have m1 : d1.val.length = d0.val.length + 64 := by simp [e1]
    step as ⟨d2, e2⟩
    · rw [deref_val]; omega
    refine spec_bind (concat_spec v (by omega)) fun w hw' => ?_
    have m2 : d2.val.length = d1.val.length + x.run.public.val.length := by simp [e2]
    have m3 := length_of hw'
    have : d2.val.length + (alloc.vec.Vec.deref w).val.length ≤ Usize.max := by rw [deref_val]; omega
    step as ⟨d3, e3⟩
    refine ⟨by simp, fun s hs => ⟨_, rfl, ?_⟩⟩
    have : (UScalar.cast .U32 x.run.d.bytes.len).val = (paramsBytes (wire φ κ) p).length := by scalar_tac
    simp only [e3, e2, e1, e0, bytes_append, deref_val, dig_slice, ha2, h2, hw', hd.bytes, Array.val_to_slice, u32_to_le, this,
      recordBytes, headBytes, owned_entries (φ := φ) (κ := κ) _ c3, ← dig_bytes, List.flatMap_def]
    rw [List.map_congr_left fun j _ => (hs j).2.1]
end Rime.Tie.Keygen
