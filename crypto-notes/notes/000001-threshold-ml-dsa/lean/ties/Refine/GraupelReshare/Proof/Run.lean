import Refine.GraupelReshare.Proof.Base
/-! # Coins, keys and tags of a run -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
namespace RunProof
theorem sort_getElem {n : ℕ} {S : Finset (Fin n)} {k : ℕ} (h : k < #S) : ∃ j ∈ S, S.sort[k]? = some j ∧ place S j = k := by
  obtain ⟨j, hj, e⟩ := exists_place h
  exact ⟨j, hj, e ▸ sort_place hj, e⟩
theorem place_erase {n : ℕ} {S : Finset (Fin n)} {me k : Fin n} (hk : k ∈ S) (hne : k ≠ me) (hme : me ∈ S) :
    place (S.erase me) k = if place S k < place S me then place S k else place S k - 1 := by
  unfold place
  have e : ({i ∈ S.erase me | i < k} : Finset (Fin n)) = ({i ∈ S | i < k} : Finset (Fin n)).erase me := by
    ext i; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [e]
  by_cases hlt : me < k
  · have : me ∈ ({i ∈ S | i < k} : Finset (Fin n)) := Finset.mem_filter.2 ⟨hme, hlt⟩
    rw [Finset.card_erase_of_mem this, if_neg (not_lt.2 (le_of_lt ((place_lt_place hme hk).2 hlt)))]
  · have : me ∉ ({i ∈ S | i < k} : Finset (Fin n)) := fun h => hlt (Finset.mem_filter.1 h).2
    rw [Finset.erase_eq_of_notMem this, if_pos ((place_lt_place hk hme).2 (lt_of_le_of_ne (not_lt.1 hlt) hne))]
theorem mem_news {L : Line} {q : Request L} {k : Number} : k ∈ news q ↔ q.New k := by
  unfold news; exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
theorem news_sub {L : Line} {q : Request L} : news q ⊆ members q := fun k hk => mem_members.2 (.inr (mem_news.1 hk))
theorem place_news {L : Line} {q : Request L} {i : Party} (h : i.val < L.n q.new) : place (news q) (newNo i) = i.val := by
  unfold place
  rw [show ({k ∈ news q | k < newNo i} : Finset Number) = ({a : Party | a < i} : Finset Party).image newNo from ?_,
    Finset.card_image_of_injective _ newNo_inj, show ({a : Party | a < i} : Finset Party) = ({a : Party | a.val < i.val} : Finset Party) from by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def], card_below _ (by omega)]
  ext k
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_news]
  rcases number_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · constructor
    · rintro ⟨h1, -⟩; exact absurd h1.1 (by rw [old_val]; omega)
    · rintro ⟨b, -, e⟩; exact absurd e.symm (old_ne_new _ _)
  · constructor
    · rintro ⟨-, h2⟩; exact ⟨a, newNo_lt.1 h2, rfl⟩
    · rintro ⟨b, h1, e⟩; rw [← newNo_inj e]
      exact ⟨⟨by rw [new_val]; omega, by rw [new_party]; have := Fin.lt_def.1 h1; omega⟩, newNo_lt.2 h1⟩
theorem place_members_new {L : Line} {q : Request L} {k : Number} (hk : k ∈ news q) :
    place (members q) k = #q.signers + place (news q) k := by
  rcases number_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact absurd (mem_news.1 hk).1 (by rw [old_val]; omega)
  · have h := (mem_news.1 hk).2; rw [new_party] at h
    rw [place_new h, place_news h]
theorem news_iff {L : Line} {q : Request L} {k : Number} (hk : k ∈ members q) :
    k ∈ news q ↔ #q.signers ≤ place (members q) k := by
  rcases number_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha := old_mem.1 hk
    rw [place_old ha]; constructor
    · intro h; exact absurd (mem_news.1 h).1 (by rw [old_val]; omega)
    · intro h; exact absurd (place_lt ha) (by omega)
  · have h := new_mem.1 hk
    exact ⟨fun _ => by rw [place_new h]; omega, fun _ => mem_news.2 ⟨by rw [new_val]; omega, by rw [new_party]; exact h⟩⟩
theorem card_news {L : Line} {q : Request L} (h : L.n q.new ≤ 128) : #(news q) = L.n q.new := by
  rw [show news q = ({i : Party | i.val < L.n q.new} : Finset Party).image newNo from ?_,
    Finset.card_image_of_injective _ newNo_inj, card_below _ h]
  ext k
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_news]
  rcases number_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · constructor
    · rintro ⟨h1, -⟩; exact absurd h1 (by rw [old_val]; omega)
    · rintro ⟨b, -, e⟩; exact absurd e.symm (old_ne_new _ _)
  · constructor
    · rintro ⟨-, h2⟩; rw [new_party] at h2; exact ⟨a, h2, rfl⟩
    · rintro ⟨b, h1, e⟩; rw [← newNo_inj e]; exact ⟨by rw [new_val]; omega, by rw [new_party]; exact h1⟩
end RunProof
open RunProof

variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) (x : graupel_reshare.Run) (o : Role C.L)
theorem vec_full {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) v () =
    .ok v.slice := by
  simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index]
theorem numbers_at (hx : C.HoldsRun c g x o) {k : Number} (hk : k ∈ members o.q) :
    place (members o.q) k < x.numbers.val.length ∧ (x.numbers.val[place (members o.q) k]!).val = k.val + 1 := by
  have e := hx.2.2.2.2.2.2.2.1
  have hl : x.numbers.val.length = #(members o.q) := by
    have := congrArg List.length e; rw [nats_length, List.length_map, Finset.length_sort] at this; exact this
  have hp := place_lt hk
  refine ⟨hl ▸ hp, ?_⟩
  have h1 : (nats x.numbers.val)[place (members o.q) k]? = ((members o.q).sort.map (·.val + 1))[place (members o.q) k]? := by
    rw [e]
  unfold nats at h1
  rw [List.getElem?_map, List.getElem?_map, sort_place hk, List.getElem?_eq_getElem (by omega)] at h1
  rw [getElem!_pos _ _ (by omega)]
  exact Option.some.inj h1
theorem place_me (hx : C.HoldsRun c g x o) : x.place.val = place (members o.q) o.me := hx.2.2.2.2.2.2.1
theorem me_mem (hx : C.HoldsRun c g x o) : o.me ∈ members o.q := hx.2.2.2.2.1
theorem spec_ok_of {α : Type} {x : α} {P : α → Prop} (h : P x) : (.ok x : Result α) ⦃ y => P y ⦄ := by simpa using h
theorem tag_val : graupel_reshare.TAG.val = 32 := by unfold graupel_reshare.TAG; rfl
theorem tag_eq : graupel_reshare.TAG = 32#usize := by unfold graupel_reshare.TAG; rfl
theorem cmp32_spec (reply : Slice U8) (at' : Usize) (due : Str 32#usize) (wrong : U8) (h : 32 * (at'.val + 1) ≤ reply.length) :
    graupel_reshare.tags_hold_loop0_loop0 ⟨0#usize, graupel_reshare.TAG⟩ reply wrong at' due ⦃ w =>
      (w = 0#u8 ↔ wrong = 0#u8 ∧ (reply.val.drop (32 * at'.val)).take 32 = due.val) ⦄ := by
  have := usize_big
  have hd := due.property
  unfold graupel_reshare.tags_hold_loop0_loop0
  refine index_loop _ (fun k (w : U8) => w = 0#u8 ↔ wrong = 0#u8 ∧ ∀ b < k, reply.val[32 * at'.val + b]! = due.val[b]!)
    _ _ _ _ (Nat.zero_le _) ⟨fun h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩, fun h => h.1⟩ ?_ ?_
  · intro b it it' w hb hn hw
    have hb' : b.val < 32 := tag_val ▸ hb
    have hl : 32 * at'.val + 32 ≤ reply.val.length := by simpa [Slice.length, Nat.mul_succ] using h
    simp only [graupel_reshare.tags_hold_loop0_loop0.body, hn, bind_tc_ok, graupel_reshare.TAG]
    step*
    refine ⟨_, rfl, ?_⟩
    have e : wrong1 = 0#u8 ↔ w = 0#u8 ∧ reply.val[32 * at'.val + b.val]! = due.val[b.val]! := by
      simp only [UScalar.eq_equiv_bv_eq, wrong1_post1, i4_post1, i_post, i3_post, i2_post, i1_post]
      rw [getElem!_pos _ _ (by scalar_tac), getElem!_pos _ _ (by scalar_tac)]
      simp [UScalar.eq_equiv_bv_eq]
      exact fun _ => eq_comm
    rw [e, hw]
    constructor
    · rintro ⟨⟨a, b'⟩, c⟩; exact ⟨a, fun j hj => by rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl; exacts [b' j hj, c]⟩
    · rintro ⟨a, b'⟩; exact ⟨⟨a, fun j hj => b' j (by omega)⟩, b' _ (by omega)⟩
  · intro it it' w hn hw
    simp only [graupel_reshare.tags_hold_loop0_loop0.body, hn, bind_tc_ok]
    refine spec_ok_of ⟨_, rfl, hw.trans (and_congr_right fun _ => ⟨fun hh => ?_, fun hh b hb => ?_⟩)⟩
    · have hl : 32 * at'.val + 32 ≤ reply.val.length := by simpa [Slice.length, Nat.mul_succ] using h
      refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
      have := hh j (by rw [tag_val]; simpa using h2)
      simp only [List.getElem_take, List.getElem_drop]
      rwa [getElem!_pos _ _ (by simp at h1; omega), getElem!_pos _ _ (by simpa using h2)] at this
    · have hl : 32 * at'.val + 32 ≤ reply.val.length := by simpa [Slice.length, Nat.mul_succ] using h
      rw [tag_val] at hb
      have e1 := congrArg (fun l : List U8 => l[b]!) hh
      have hd : due.val.length = 32 := by simp
      have h1 : b < ((reply.val.drop (32 * at'.val)).take 32).length := by rw [List.length_take, List.length_drop]; omega
      rw [← e1, getElem!_pos ((reply.val.drop (32 * at'.val)).take 32) b h1, getElem!_pos reply.val (32 * at'.val + b) (by omega),
        List.getElem_take, List.getElem_drop]
theorem coins_spec (word : Slice U8) (view : Str 64#usize) (length : Usize) (d : Draw) (hx : C.HoldsRun c g x o)
    (hw : bytes word.val = ascii (drawName d))
    (hl : length.val = (drawBytes d (C.F.prf (C.coin c g o.me) (.draw o.me o.fresh d (dig view)))).length) :
    @graupel_reshare.Run.coins C.X x word 0#usize view length ⦃ v =>
      bytes v.val.val = drawBytes d (C.F.prf (C.coin c g o.me) (.draw o.me o.fresh d (dig view))) ⦄ := by
  obtain ⟨hp, hn⟩ := numbers_at C c g x o hx (me_mem C c g x o hx)
  have hpl := place_me C c g x o hx
  unfold graupel_reshare.Run.coins
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  simp only [vec_full, full_index, bind_tc_ok]
  step as ⟨i, hi⟩
  refine C.prfs.draw _ _ _ _ _ _ _ _ _ d (show Are x.lasting.val.slice.val _ from hx.2.2.2.2.2.2.2.2.1) ?_ (by simpa using hx.2.2.2.2.2.2.2.2.2.1) hw hl
  show i.val = o.me.val + 1
  rw [hi, ← hn, getElem!_pos _ _ (hpl ▸ hp)]; simp only [hpl]
theorem key_spec (other : Usize) (k : Number) (rid : Digest) (hx : C.Joined c g r x o rid) (hk : k ∈ members o.q) (hne : k ≠ o.me)
    (ho : other.val = place (members o.q) k) : graupel_reshare.Run.key x other ⦃ v => Are v.val (C.pairKey g r o k) ⦄ := by
  have hr := hx.1
  have hl := hr.2.2.2.2.2.2.2.2.2.2.1
  have hp := place_lt hk
  have := usize_big
  have hc : #(members o.q) ≤ 256 := by simpa using (members o.q).card_le_univ
  unfold graupel_reshare.Run.key graupel.pads.PAIR_KEY
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step*
  simp_all only
  have e : List.slice (32 * place (members o.q) k) (32 * (place (members o.q) k + 1)) x.keys.val.val = C.keyAt x o.q k := by
    rw [Setting.keyAt, List.slice, Nat.mul_succ, Nat.add_sub_cancel_left]
  rw [e, Setting.pairKey]
  split
  · exact hx.2.2 k ‹_›
  · exact hr.2.2.2.2.2.2.2.2.2.2.2 k hk hne ‹_›
theorem pair_spec (other : Usize) (k : Number) (hx : C.HoldsRun c g x o) (hk : k ∈ members o.q)
    (ho : other.val = place (members o.q) k) :
    graupel_reshare.Run.pair x other ⦃ a b => Counts a (min o.me k) ∧ Counts b (max o.me k) ⦄ := by
  obtain ⟨hp, hn⟩ := numbers_at C c g x o hx (me_mem C c g x o hx)
  obtain ⟨hp', hn'⟩ := numbers_at C c g x o hx hk
  have hpl := place_me C c g x o hx
  unfold graupel_reshare.Run.pair
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have ea : a.val = o.me.val + 1 := by rw [ha, ← hn, getElem!_pos _ _ (hpl ▸ hp)]; simp only [hpl]
  have eb : b.val = k.val + 1 := by rw [hb, ← hn', getElem!_pos _ _ (ho ▸ hp')]; simp only [ho]
  split
  · rename_i h; have : o.me < k := by rw [Fin.lt_def]; scalar_tac
    simp [Counts, min_eq_left this.le, max_eq_right this.le, ea, eb]
  · rename_i h; have : k ≤ o.me := by rw [Fin.le_def]; scalar_tac
    simp [Counts, min_eq_right this, max_eq_left this, ea, eb]
theorem tag_spec (other : Usize) (word : Slice U8) (view : Str 64#usize) (k : Number) (rid : Digest) (t : TagName)
    (hx : C.Joined c g r x o rid) (hk : k ∈ members o.q) (hne : k ≠ o.me) (ho : other.val = place (members o.q) k)
    (hw : bytes word.val = ascii (tagName t)) :
    @graupel_reshare.Run.tag C.X x other word view ⦃ v => Are v.val (C.tagOf g r o rid t (dig view) k o.me) ⦄ := by
  have hr := hx.1
  obtain ⟨hp, hn⟩ := numbers_at C c g x o hr (me_mem C c g x o hr)
  have hpl := place_me C c g x o hr
  unfold graupel_reshare.Run.tag graupel_reshare.Run.tag_between
  step with pair_spec C c g x o other k hr hk ho as ⟨lo, hi, hlo, hhi⟩
  step with key_spec C c g r x o other k rid hx hk hne ho as ⟨s, hs⟩
  step as ⟨f, hf⟩
  have ef : Counts f o.me := by show f.val = _; rw [hf, ← hn, getElem!_pos _ _ (hpl ▸ hp)]; simp only [hpl]
  exact C.prfs.tag _ _ _ _ _ _ _ _ (o.tagIn rid t (dig view) k o.me) hs hx.2.1 hlo hhi hw ef rfl
theorem tag_from_spec (other : Usize) (word : Slice U8) (view : Str 64#usize) (k : Number) (rid : Digest) (t : TagName)
    (hx : C.Joined c g r x o rid) (hk : k ∈ members o.q) (hne : k ≠ o.me) (ho : other.val = place (members o.q) k)
    (hw : bytes word.val = ascii (tagName t)) :
    @graupel_reshare.Run.tag_from C.X x other word view ⦃ v => Are v.val (C.tagOf g r o rid t (dig view) k k) ⦄ := by
  have hr := hx.1
  obtain ⟨hp, hn⟩ := numbers_at C c g x o hr hk
  unfold graupel_reshare.Run.tag_from graupel_reshare.Run.tag_between
  step with pair_spec C c g x o other k hr hk ho as ⟨lo, hi, hlo, hhi⟩
  step with key_spec C c g r x o other k rid hx hk hne ho as ⟨s, hs⟩
  step as ⟨f, hf⟩
  have ef : Counts f k := by show f.val = _; rw [hf, ← hn, getElem!_pos _ _ (ho ▸ hp)]; simp only [ho]
  exact C.prfs.tag _ _ _ _ _ _ _ _ (o.tagIn rid t (dig view) k k) hs hx.2.1 hlo hhi hw ef rfl
/-- The verdict on the tags that the others of S owe. -/
def Verdict (S : Finset Number) (rid : Digest) (t : TagName) (view : Digest) (reply : List U8)
    (out : core.result.Result Unit graupel.Abort) : Prop :=
  (reply.length ≠ 32 * (#S - 1) → out = .Err .Malformed) ∧ ∀ y : Number → Option Key, On (fun k => k ∈ S ∧ k ≠ o.me) y →
    bytes reply = row (entries y) →
    out = if ∀ k, k ∈ S ∧ k ≠ o.me → y k = some (C.tagOf g r o rid t view k k) then .Ok () else .Err .BadTag
/-- Distinct members of S have distinct places. -/
theorem place_inj' {S : Finset Number} {i j : Number} (hi : i ∈ S) (hj : j ∈ S) (h : place S i = place S j) : i = j := by
  have := sort_place hi; rw [h, sort_place hj] at this; exact (Option.some.inj this).symm
def atOf (p j : ℕ) : ℕ := if j < p then j else j - 1
theorem verdict_of (S : Finset Number) (rid : Digest) (t : TagName) (view : Digest) (reply : List U8)
    (hme : o.me ∈ S) (wrong : U8)
    (hw : reply.length = 32 * (#S - 1) → (wrong = 0#u8 ↔ ∀ k ∈ S, k ≠ o.me →
      Are ((reply.drop (32 * atOf (place S o.me) (place S k))).take 32) (C.tagOf g r o rid t view k k))) :
    Verdict C g r o S rid t view reply
      (if reply.length ≠ 32 * (#S - 1) then .Err .Malformed else if wrong = 0#u8 then .Ok () else .Err .BadTag) := by
  have hon : ∀ y : Number → Option Key, On (fun k => k ∈ S ∧ k ≠ o.me) y → On (· ∈ S.erase o.me) y := fun y h k => by
    show _ ↔ k ∈ S.erase o.me
    rw [Finset.mem_erase]; exact (h k).trans ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
  have hc : #(S.erase o.me) = #S - 1 := Finset.card_erase_of_mem hme
  by_cases hl : reply.length = 32 * (#S - 1)
  · rw [if_neg (not_not.2 hl)]
    refine ⟨fun h => absurd hl h, fun y hy hr => ?_⟩
    have key : ∀ k ∈ S, k ≠ o.me → (Are ((reply.drop (32 * atOf (place S o.me) (place S k))).take 32) (C.tagOf g r o rid t view k k) ↔
        y k = some (C.tagOf g r o rid t view k k)) := fun k hk hne => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hy k).2 ⟨hk, hne⟩)
      have e : atOf (place S o.me) (place S k) = place (S.erase o.me) k := by rw [place_erase hk hne hme, atOf]
      rw [Are, bytes_take, bytes_drop, hr, e, row_piece _ _ v (by rw [entries_place (hon y hy) (Finset.mem_erase.2 ⟨hne, hk⟩), hv]), hv,
        List.ofFn_inj, Option.some.injEq]
    by_cases hh : wrong = 0#u8
    · rw [if_pos hh, if_pos (fun k ⟨hk, hne⟩ => (key k hk hne).1 ((hw hl).1 hh k hk hne))]
    · rw [if_neg hh, if_neg (fun h => hh ((hw hl).2 fun k hk hne => (key k hk hne).2 (h k ⟨hk, hne⟩)))]
  · rw [if_pos hl]
    refine ⟨fun _ => rfl, fun y hy hr => absurd ?_ hl⟩
    rw [← bytes_length, hr, row_length, entries_length (hon y hy), hc]
theorem u8_zero (z : U8) : z = 0#u8 ↔ z.val = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
theorem tags_loop_spec (reply word : Slice U8) (view : Str 64#usize) (n : Usize) (rid : Digest) (t : TagName)
    (hx : C.Joined c g r x o rid) (hw : bytes word.val = ascii (tagName t)) (hn : n.val = #(members o.q))
    (hl : reply.val.length = 32 * (#(members o.q) - 1)) :
    @graupel_reshare.tags_hold_loop0 C.X ⟨0#usize, n⟩ x reply word view 0#u8 0#usize ⦃ w => (w = 0#u8 ↔
      ∀ k ∈ members o.q, k ≠ o.me → Are ((reply.val.drop (32 * atOf (place (members o.q) o.me) (place (members o.q) k))).take 32)
        (C.tagOf g r o rid t (dig view) k k)) ⦄ := by
  have hr := hx.1
  have hme := me_mem C c g x o hr
  have hpl := place_me C c g x o hr
  have hpm := place_lt hme
  set S := members o.q
  set p := place S o.me
  have := usize_big
  have hS : #S ≤ 256 := by simpa using S.card_le_univ
  unfold graupel_reshare.tags_hold_loop0
  refine index_loop _ (fun m (s : U8 × Usize) => s.2.val + (decide (p < m)).toNat = m ∧ (s.1.val = 0 ↔
      ∀ k ∈ S, k ≠ o.me → place S k < m → Are ((reply.val.drop (32 * atOf p (place S k))).take 32) (C.tagOf g r o rid t (dig view) k k)))
    _ _ _ _ (Nat.zero_le _) (by constructor <;> simp) ?_ ?_
  · rintro m it it' ⟨w, a⟩ hm hit ⟨ha, hw'⟩
    dsimp only at ha hw' ⊢
    rw [show @graupel_reshare.tags_hold_loop0.body C.X x reply word view it w a = (if (m != x.place) = true then (do
        let due ← @graupel_reshare.Run.tag_from C.X x m word view
        let wrong1 ← graupel_reshare.tags_hold_loop0_loop0 ⟨0#usize, graupel_reshare.TAG⟩ reply w a due
        let at1 ← a + 1#usize
        .ok (ControlFlow.cont (it', wrong1, at1))) else .ok (ControlFlow.cont (it', w, a))) from by
      simp only [graupel_reshare.tags_hold_loop0.body, hit, bind_tc_ok]; rfl]
    obtain ⟨k, hk, -, ek⟩ := sort_getElem (S := S) (k := m.val) (by omega)
    have hpx : x.place.val = p := hpl
    by_cases hmp : m.val = p
    swap
    · have hc : (m != x.place) = true := by simp; scalar_tac
      rw [if_pos hc]
      have hkne : k ≠ o.me := fun e => hmp (by rw [← ek, e])
      step with tag_from_spec C c g r x o m word view k rid t hx hk hkne ek.symm hw as ⟨due, hdue⟩
      have hmS : m.val < #S := by rw [← hn]; scalar_tac
      have hat : a.val = atOf p m.val := by
        unfold atOf; split_ifs with h3 <;> by_cases h : p < m.val <;> simp [h] at ha <;> omega
      have hab : 32 * (a.val + 1) ≤ reply.length := by
        rw [hat, atOf]; simp only [Slice.length, hl]; split_ifs <;> (apply Nat.mul_le_mul_left; omega)
      step with cmp32_spec reply a due w hab as ⟨w', hw''⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · show a'.val + _ = _
        rw [ha']; by_cases h1 : p < m.val <;> by_cases h2 : p < m.val + 1 <;> simp [h1, h2] at ha ⊢ <;> omega
      show w'.val = 0 ↔ _
      rw [← u8_zero, hw'', u8_zero, hw']
      have piece_iff : (reply.val.drop (32 * a.val)).take 32 = due.val ↔
          Are ((reply.val.drop (32 * atOf p (place S k))).take 32) (C.tagOf g r o rid t (dig view) k k) := by
        rw [Are, ← hdue, ek, ← hat]; exact ⟨fun h => h ▸ rfl, fun h => bytes_inj.1 h⟩
      rw [piece_iff]
      constructor
      · rintro ⟨h1, h2⟩ k' hk' hne' hlt
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h3 | h3
        · exact h1 k' hk' hne' h3
        · obtain rfl : k' = k := place_inj' hk' hk (h3.trans ek.symm); exact h2
      · exact fun h => ⟨fun k' hk' hne' hlt => h k' hk' hne' (by omega), h k hk hkne (by omega)⟩
    · have hc : ¬ (m != x.place) = true := by simp; scalar_tac
      rw [if_neg hc]
      refine ⟨_, rfl, by show a.val + _ = _; by_cases h2 : p < m.val + 1 <;> simp [h2, hmp] at ha ⊢ <;> omega, hw'.trans ⟨fun h k' hk' hne hlt => h k' hk' hne ?_,
        fun h k' hk' hne hlt => h k' hk' hne (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h1 | h1
      · exact h1
      · exact (hne (place_inj' hk' hme (h1.trans hmp))).elim
  · rintro it it' ⟨w, a⟩ hit ⟨-, hw'⟩
    dsimp only at hw' ⊢
    unfold graupel_reshare.tags_hold_loop0.body
    simp only [show core.iter.range.IteratorRange.next core.iter.range.StepUsize it = _ from hit, bind_tc_ok]
    exact ⟨_, rfl, (u8_zero w).trans (hw'.trans ⟨fun h k hk hne => h k hk hne (by rw [hn]; exact place_lt hk), fun h k hk hne _ => h k hk hne⟩)⟩
theorem tags_new_loop_spec (reply word : Slice U8) (view : Str 64#usize) (lo n : Usize) (rid : Digest) (t : TagName)
    (hx : C.Joined c g r x o rid) (hme' : 128 ≤ o.me.val) (hw : bytes word.val = ascii (tagName t)) (hlo : lo.val = #o.q.signers)
    (hn : n.val = #(members o.q)) (hl : reply.val.length = 32 * (#(news o.q) - 1)) :
    @graupel_reshare.tags_hold_loop0 C.X ⟨lo, n⟩ x reply word view 0#u8 0#usize ⦃ w => (w = 0#u8 ↔
      ∀ k ∈ news o.q, k ≠ o.me → Are ((reply.val.drop (32 * atOf (place (news o.q) o.me) (place (news o.q) k))).take 32)
        (C.tagOf g r o rid t (dig view) k k)) ⦄ := by
  have hr := hx.1
  have hme := me_mem C c g x o hr
  have hpl := place_me C c g x o hr
  have hpm := place_lt hme
  have hN := (C.sizes o.q.new).2.2
  have hmeN : o.me ∈ news o.q := (news_iff hme).2 (by
    rcases number_cases o.me with ⟨j, hj⟩ | ⟨i, hi⟩
    · rw [hj, old_val] at hme'; omega
    · rw [hi] at hme ⊢; rw [place_new (new_mem.1 hme)]; omega)
  have hcard : #(members o.q) = #o.q.signers + #(news o.q) := by rw [card_members hN, card_news hN]
  set S := members o.q
  set T := news o.q
  set p := place S o.me
  set pT := place T o.me
  have hpp : p = lo.val + pT := by rw [hlo]; exact place_members_new hmeN
  have hpT := place_lt hmeN
  have := usize_big
  have hS : #S ≤ 256 := by simpa using S.card_le_univ
  unfold graupel_reshare.tags_hold_loop0
  refine index_loop _ (fun m (s : U8 × Usize) => lo.val ≤ m ∧ s.2.val + (decide (p < m)).toNat = m - lo.val ∧ (s.1.val = 0 ↔
      ∀ k ∈ T, k ≠ o.me → place S k < m → Are ((reply.val.drop (32 * atOf pT (place T k))).take 32) (C.tagOf g r o rid t (dig view) k k)))
    _ _ _ _ (by rw [hlo, hn, hcard]; omega) (by
      refine ⟨le_rfl, by simp only [show ¬ p < lo.val by omega, decide_false, Bool.toNat_false]; simp, ?_⟩
      refine ⟨fun _ k hk _ hlt => ?_, fun _ => by simp⟩
      have h0 : #o.q.signers ≤ place S k := (news_iff (news_sub hk)).1 hk
      rw [← hlo] at h0; exact absurd hlt (by omega)) ?_ ?_
  · rintro m it it' ⟨w, a⟩ hm hit ⟨hlm, ha, hw'⟩
    dsimp only at ha hw' ⊢
    rw [show @graupel_reshare.tags_hold_loop0.body C.X x reply word view it w a = (if (m != x.place) = true then (do
        let due ← @graupel_reshare.Run.tag_from C.X x m word view
        let wrong1 ← graupel_reshare.tags_hold_loop0_loop0 ⟨0#usize, graupel_reshare.TAG⟩ reply w a due
        let at1 ← a + 1#usize
        .ok (ControlFlow.cont (it', wrong1, at1))) else .ok (ControlFlow.cont (it', w, a))) from by
      simp only [graupel_reshare.tags_hold_loop0.body, hit, bind_tc_ok]; rfl]
    obtain ⟨k, hk, -, ek⟩ := sort_getElem (S := S) (k := m.val) (by omega)
    have hkT : k ∈ T := (news_iff hk).2 (by rw [ek]; omega)
    have ekT : place T k = m.val - lo.val := by
      have h0 : place S k = #o.q.signers + place T k := place_members_new hkT
      rw [← hlo] at h0; omega
    have hpx : x.place.val = p := hpl
    by_cases hmp : m.val = p
    swap
    · have hc : (m != x.place) = true := by simp; scalar_tac
      rw [if_pos hc]
      have hkne : k ≠ o.me := fun e => hmp (by rw [← ek, e])
      step with tag_from_spec C c g r x o m word view k rid t hx hk hkne ek.symm hw as ⟨due, hdue⟩
      have hat : a.val = atOf pT (m.val - lo.val) := by
        unfold atOf; split_ifs with h3 <;> by_cases h : p < m.val <;> simp [h] at ha <;> omega
      have hab : 32 * (a.val + 1) ≤ reply.length := by
        rw [hat, atOf]; simp only [Slice.length, hl]; split_ifs <;> (apply Nat.mul_le_mul_left; omega)
      step with cmp32_spec reply a due w hab as ⟨w', hw''⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, by omega, ?_, ?_⟩
      · show a'.val + _ = _
        rw [ha']; by_cases h1 : p < m.val <;> by_cases h2 : p < m.val + 1 <;> simp [h1, h2] at ha ⊢ <;> omega
      show w'.val = 0 ↔ _
      rw [← u8_zero, hw'', u8_zero, hw']
      have piece_iff : (reply.val.drop (32 * a.val)).take 32 = due.val ↔
          Are ((reply.val.drop (32 * atOf pT (place T k))).take 32) (C.tagOf g r o rid t (dig view) k k) := by
        rw [Are, ← hdue, ekT, ← hat]; exact ⟨fun h => h ▸ rfl, fun h => bytes_inj.1 h⟩
      rw [piece_iff]
      constructor
      · rintro ⟨h1, h2⟩ k' hk' hne' hlt
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h3 | h3
        · exact h1 k' hk' hne' h3
        · obtain rfl : k' = k := place_inj' (news_sub hk') hk (h3.trans ek.symm); exact h2
      · exact fun h => ⟨fun k' hk' hne' hlt => h k' hk' hne' (by omega), h k hkT hkne (by omega)⟩
    · have hc : ¬ (m != x.place) = true := by simp; scalar_tac
      rw [if_neg hc]
      refine ⟨_, rfl, by omega, by show a.val + _ = _; by_cases h2 : p < m.val + 1 <;> simp [h2, hmp] at ha ⊢ <;> omega,
        hw'.trans ⟨fun h k' hk' hne hlt => h k' hk' hne ?_, fun h k' hk' hne hlt => h k' hk' hne (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h1 | h1
      · exact h1
      · exact (hne (place_inj' (news_sub hk') hme (h1.trans hmp))).elim
  · rintro it it' ⟨w, a⟩ hit ⟨-, -, hw'⟩
    dsimp only at hw' ⊢
    unfold graupel_reshare.tags_hold_loop0.body
    simp only [show core.iter.range.IteratorRange.next core.iter.range.StepUsize it = _ from hit, bind_tc_ok]
    exact ⟨_, rfl, (u8_zero w).trans (hw'.trans ⟨fun h k hk hne => h k hk hne (by rw [hn]; exact place_lt (news_sub hk)),
      fun h k hk hne _ => h k hk hne⟩)⟩
theorem tags_hold_spec (reply word : Slice U8) (view : Str 64#usize) (n : Usize) (rid : Digest) (t : TagName)
    (hx : C.Joined c g r x o rid) (hw : bytes word.val = ascii (tagName t)) (hn : n.val = #(members o.q)) :
    @graupel_reshare.tags_hold C.X x reply word view n ⦃ out => Verdict C g r o (members o.q) rid t (dig view) reply.val out ⦄ := by
  have hr := hx.1
  have hme := me_mem C c g x o hr
  have := usize_big
  have hS : #(members o.q) ≤ 256 := by simpa using (members o.q).card_le_univ
  have h1 := Finset.card_pos.2 ⟨_, hme⟩
  have hme := me_mem C c g x o hx.1
  have := usize_big
  have hS : #(members o.q) ≤ 256 := by simpa using (members o.q).card_le_univ
  have h1 := Finset.card_pos.2 ⟨_, hme⟩
  unfold graupel_reshare.tags_hold
  rw [tag_eq]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have e2' : i2.val = 32 * (#(members o.q) - 1) := by rw [e2, e1, hn]
  by_cases hl : reply.val.length = 32 * (#(members o.q) - 1)
  · rw [if_neg (by simp; scalar_tac)]
    step with tags_loop_spec C c g r x o reply word view n rid t hx hw hn hl as ⟨w, hw'⟩
    step as ⟨w1, hw1⟩
    step as ⟨b, hb⟩
    have hv := verdict_of C g r o (members o.q) rid t (dig view) reply.val hme w (fun _ => hw')
    rw [if_neg (not_not.2 hl)] at hv
    by_cases hh : w = 0#u8
    · rw [if_pos hh] at hv; rw [if_pos (by rw [hb, hw1]; simpa using hh)]; exact spec_ok_of hv
    · rw [if_neg hh] at hv; rw [if_neg (by rw [hb, hw1]; simpa using hh)]; exact spec_ok_of hv
  · rw [if_pos (by simp; scalar_tac)]
    have hv := verdict_of C g r o (members o.q) rid t (dig view) reply.val hme 0#u8 (fun h => absurd h hl)
    rw [if_pos hl] at hv
    exact spec_ok_of hv
theorem new_loop_eq (it : core.ops.range.Range Usize) (reply word : Slice U8) (view : Str 64#usize) (w : U8) (a : Usize) :
    @graupel_reshare.tags_hold_new_loop0 C.X it x.task x.place x.numbers x.lasting x.fresh x.keys x.id reply word view w a =
      @graupel_reshare.tags_hold_loop0 C.X it x reply word view w a := by
  unfold graupel_reshare.tags_hold_new_loop0 graupel_reshare.tags_hold_loop0
  rfl
theorem tags_hold_new_spec (reply word : Slice U8) (view : Str 64#usize) (old : Usize) (rid : Digest) (t : TagName)
    (hx : C.Joined c g r x o rid) (hme : 128 ≤ o.me.val) (hw : bytes word.val = ascii (tagName t)) (hn : old.val = #o.q.signers) :
    @graupel_reshare.tags_hold_new C.X x reply word view old ⦃ out => Verdict C g r o (news o.q) rid t (dig view) reply.val out ⦄ := by
  have hr := hx.1
  have hme' := hme
  have hme := me_mem C c g x o hr
  have hN := (C.sizes o.q.new).2.2
  have hmeN : o.me ∈ news o.q := (news_iff hme).2 (by
    rcases number_cases o.me with ⟨j, hj⟩ | ⟨i, hi⟩
    · have := hme'; rw [hj, old_val] at this; omega
    · rw [hi] at hme ⊢; rw [place_new (new_mem.1 hme)]; omega)
  have hcard : #(members o.q) = #o.q.signers + #(news o.q) := by rw [card_members hN, card_news hN]
  have h1 := Finset.card_pos.2 ⟨_, hmeN⟩
  have hnl : x.numbers.val.length = #(members o.q) := by
    have := congrArg List.length hr.2.2.2.2.2.2.2.1; rwa [nats_length, List.length_map, Finset.length_sort] at this
  have := usize_big
  have hS : #(members o.q) ≤ 256 := by simpa using (members o.q).card_le_univ
  unfold graupel_reshare.tags_hold_new
  rw [tag_eq]
  step as ⟨n', en⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have e3' : i3.val = 32 * (#(news o.q) - 1) := by rw [e3, e2, en]; simp [hnl, hcard, hn]
  by_cases hl : reply.val.length = 32 * (#(news o.q) - 1)
  · rw [if_neg (by simp; scalar_tac)]
    step as ⟨i4, e4⟩
    rw [new_loop_eq]
    step with tags_new_loop_spec C c g r x o reply word view old i4 rid t hx hme' hw hn (by rw [e4, en]; simp [hnl, hcard, hn]) hl as ⟨w, hw'⟩
    step as ⟨w1, hw1⟩
    step as ⟨b, hb⟩
    have hv := verdict_of C g r o (news o.q) rid t (dig view) reply.val hmeN w (fun _ => hw')
    rw [if_neg (not_not.2 hl)] at hv
    by_cases hh : w = 0#u8
    · rw [if_pos hh] at hv; rw [if_pos (by rw [hb, hw1]; simpa using hh)]; exact spec_ok_of hv
    · rw [if_neg hh] at hv; rw [if_neg (by rw [hb, hw1]; simpa using hh)]; exact spec_ok_of hv
  · rw [if_pos (by simp; scalar_tac)]
    have hv := verdict_of C g r o (news o.q) rid t (dig view) reply.val hmeN 0#u8 (fun h => absurd h hl)
    rw [if_pos hl] at hv
    exact spec_ok_of hv
end Refine.GraupelReshare
