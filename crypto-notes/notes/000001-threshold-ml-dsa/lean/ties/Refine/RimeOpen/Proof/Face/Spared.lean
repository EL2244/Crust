import Refine.RimeOpen.Proof.Face.Base
import Refine.RimeOpen.Proof.Host
/-! # Whom the public calls spare -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} {α β : Type} {i : Fin ℓ.n}
  {S : SignerSet (G φ κ)} {u : Table ℓ}

theorem refused_spared {r : Res α} (h : Refuses r .refused) : Spared r i := fun n => nomatch refuses_unique h n
theorem ok_spared {r : Res α} {z} (h : r = .Ok z) : Spared r i := h ▸ not_refuses
theorem err_spared {r : Res β} {e} (h : r = .Err e) (s : Spared (.Err e : Res α) i) : Spared r i := by
  subst h; rintro ⟨_, ⟨⟩, n⟩; exact s ⟨_, rfl, n⟩
/-- A value is the one that is brought, or it is empty. -/
theorem brought {v m} (hf : u.Fits O g v) (hb : u.Brings O g v i m) (hi : i ∈ u.signers) : u.value v i = m ∨ u.value v i = [] := by
  unfold Table.value
  cases hw : u.waits with
  | none => exact .inr rfl
  | some w =>
    have := hb w hw
    dsimp only [Option.elim]
    split <;> rename_i e <;> rw [e] at this
    · exact (hf.2 i hi).elim (fun c => .inr (by rw [c]; rfl)) fun c => .inl (this c)
    · exact .inl this
variable [X : rime.Ext]
theorem held_slot (hu : u.signers = S.1) {w : Slice Text} {f} (h : u.Holds w f) : slot S w.val i = [] ∨ i ∈ u.signers ∧ slot S w.val i = f i := by
  unfold Table.Holds Table.Lists at h
  split_ifs at h
  · rw [hu] at h ⊢
    by_cases c : i ∈ S.1
    exacts [.inr ⟨c, each_slot h c⟩, .inl (each_out h c)]
  · exact .inl (by rw [h]; rfl)
theorem slot_brought (hu : u.signers = S.1) {v m} (hf : u.Fits O g v) (hb : u.Brings O g v i m) {w : Slice Text} {f} (h : u.Holds w f)
    (e : f i = u.value v i) : slot S w.val i = m ∨ slot S w.val i = [] := by
  rcases held_slot (i := i) hu h with c | ⟨c, d⟩
  · exact .inr c
  · rw [d, e]; exact brought hf hb c
theorem inner_spared {F k} {call : Result (Res α × OpenSession)} {r : Res β} {P} (h : Inner F k u call r P)
    (hc : call ⦃ r₀ _ => Spared r₀ i ⦄) (hP : ∀ z x, P z x → Spared r i) : Spared r i := by
  obtain ⟨r₀, x, e, p⟩ := h
  have s : Spared r₀ i := at_ok (P := fun r => _) hc e
  rcases r₀ with z | a
  exacts [hP _ _ p, err_spared p.1 s]
theorem turn_spared {k k' v z} {r : Res β} {P} (h : Turn O g k u v r k' P) (hz : u.batch = some z) (hP : u.Fits O g v.val → P z → Spared r i) :
    Spared r i := by
  unfold Turn at h
  split_ifs at h with c
  · exact refused_spared h.1
  · exact hP (not_not.1 (not_or.1 c).2) (h z hz)
variable {x : session.Signer} {y : group.Group}
theorem seated_begun {z w} (h : Seated x y i S z w) : ∃ a, Begun y i S z a := by
  induction h with
  | begin _ b => exact ⟨_, .begin b⟩
  | silent _ e ih => exact ih.elim fun _ b => ⟨_, b.silent e⟩
  | refused _ e ih =>
    obtain ⟨a, b⟩ := ih
    rcases e with ⟨v, e | e | e⟩ | ⟨_, _, _, hm, e⟩
    exacts [⟨a, b.committed e⟩, ⟨a, b.revealed e⟩, ⟨a, b.signed e⟩, ⟨a, b.reveal hm e⟩]
  | committed _ _ e ih => exact ih.imp fun _ b => b.committed e
  | reveal _ q _ _ ih => obtain ⟨_, _, _, _, hm, e, -⟩ := q; exact ih.imp fun _ b => b.reveal hm e
  | revealed _ _ e _ _ ih => exact ih.imp fun _ b => b.revealed e
  | pair _ q _ ih => obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, _, hm, e, -⟩, -⟩ := q; exact ih.imp fun _ b => b.reveal hm e
  | paired _ _ _ e ih => exact ih.imp fun _ b => b.revealed e
/-- The two values of the peer are the parts of its reply. -/
theorem both_cut {J} (hJ : Judges O g J y) {z w} (h : Seated x y i S z w) : ∀ own m m', w = .both own m m' →
    ¬ (0 < (m ++ m').length ∧ (m ++ m').length < 4867) ∧ (m ++ m').take 4867 = m := by
  induction h with
  | silent _ _ ih => exact ih
  | refused _ _ ih => exact ih
  | @pair _ _ _ _ out j m m' _ _ e =>
    rintro _ _ _ ⟨⟩
    have p := at_ok (hJ.split j out.deref) e
    split_ifs at p with c
    · exact (not_refuses p).elim
    obtain ⟨p1, p2⟩ := gives_ok p
    dsimp only at p1 p2
    rw [← bytes_append, p1, p2, List.take_append_drop, Rust.bytes_length, bytes_take]
    exact ⟨c, rfl⟩
  | _ => exact fun _ _ _ => nofun
/-- revealed, where the value of party i is not cut. -/
theorem revealed_other {J F} (hF : DeskFace O g J F y) {k z} {v : Slice Text} (hk : F k u) (hz : u.batch = some z) (np : ¬ u.Peer i)
    (inner : u.Fits O g v.val → ∀ w f, u.Holds w f → f i = u.value v.val i → OpenSession.revealed z y w ⦃ r _ => Spared r i ⦄) :
    k.revealed y v ⦃ r _ => Spared r i ⦄ := by
  refine spec_mono (hF.revealed k u v hk) fun ⟨r, k'⟩ p => turn_spared p hz fun hf ⟨p1, p2⟩ => ?_
  by_cases c : ∀ j, ¬ u.Peer j
  · obtain ⟨w, h1, h2⟩ := p1 c
    exact inner_spared h2 (inner hf w _ h1 rfl) fun _ _ q => gives_spared q.1 _
  obtain ⟨j, hj⟩ := not_forall.1 c
  replace hj := not_not.1 hj
  have ne : i ≠ j := fun e => np (e ▸ hj)
  have p := p2 j hj
  dsimp only at p
  split_ifs at p
  · obtain ⟨l, el, rfl, -⟩ := p
    rintro ⟨_, ⟨⟩, n⟩
    exact ne (Fin.ext (by simp only [why, Why.party.injEq] at n; omega))
  · obtain ⟨w, h1, h2⟩ := p
    exact inner_spared h2 (inner hf w _ h1 (Function.update_of_ne ne ..)) fun _ _ q => gives_spared q.1 _
/-- revealed, where party i is the peer. -/
theorem revealed_peer {J F} (hF : DeskFace O g J F y) {k z} {v : Slice Text} (hk : F k u) (hz : u.batch = some z) (hp : u.Peer i)
    (inner : u.Fits O g v.val → ¬ (0 < (u.value v.val i).length ∧ (u.value v.val i).length < 4867) ∧
      ∀ w f, u.Holds w f → f i = (u.value v.val i).take 4867 → OpenSession.revealed z y w ⦃ r _ => Spared r i ⦄) :
    k.revealed y v ⦃ r _ => Spared r i ⦄ := by
  refine spec_mono (hF.revealed k u v hk) fun ⟨r, k'⟩ p => turn_spared p hz fun hf ⟨_, p2⟩ => ?_
  have p := p2 i hp
  dsimp only at p
  rw [if_neg (inner hf).1] at p
  obtain ⟨w, h1, h2⟩ := p
  exact inner_spared h2 ((inner hf).2 w _ h1 (Function.update_self ..)) fun _ _ q => gives_spared q.1 _
theorem faceSpares (hℓ : ℓ ∈ lines) {J F y} (hJ : Judges O g J y) (hF : DeskFace O g J F y) {x i S} (h : Fair x y i S) : FaceSpares O g F x y i S where
  begin k u o hd v salts hk hu hv ho ha := by
    have big := Sess.big
    refine spec_mono (hF.begin k u v salts hk hv) fun ⟨r, k'⟩ p => ?_
    change (if _ then _ else _) at p
    split_ifs at p with c
    · exact refused_spared p.1
    obtain ⟨nb, hf⟩ := not_or.1 c
    replace hf := not_not.1 hf
    have held := (hF.sound k u hk).2.2.2 (Option.not_isSome_iff_eq_none.1 nb)
    obtain ⟨w, s, r₀, hw, hs, e, p⟩ := p
    have room (j) (hj : j ∈ u.signers) : Room (u.value v.val j).length := by
      unfold Table.value
      cases c : u.waits with
      | none => show Room 0; unfold Room; omega
      | some f =>
        dsimp only [Option.elim]
        split <;> rename_i d
        · have : Room (u.slot v.val j).length := by
            rw [Table.slot, entry, List.getD_eq_getElem?_getD]
            cases n : (owned v.val)[(listOf u.signers).idxOf j]? with
            | none => show Room 0; unfold Room; omega
            | some b =>
              obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? n)
              simpa using hv t ht
          unfold Room at this ⊢; rw [List.length_drop]; omega
        · unfold Room; rcases held f c j hj _ d with z | z <;> simp only [z, List.length_nil] <;> omega
    have rooms : ∀ b ∈ w.val, Room b.val.length := fun b hb => by
      unfold Table.Holds Table.Lists Each at hw
      split_ifs at hw
      · have m : bytes b.val ∈ owned w.val := List.mem_map_of_mem hb
        rw [hw] at m
        obtain ⟨j, hj, ej⟩ := List.mem_map.1 m
        rw [← Rust.bytes_length, ← ej]; exact room j ((mem_listOf ..).1 hj)
      · rw [hw] at hb; cases hb
    have B : Begins y S w r₀ := ⟨s, salts, hu ▸ hs, rooms, e⟩
    have s₀ : Spared r₀ i := by
      rcases held_slot (i := i) hu hw with c | ⟨c, d⟩
      · exact h.empty.1 w r₀ c B
      unfold Table.value at d
      cases n : u.waits with
      | none => rw [n] at d; exact h.empty.1 w r₀ d B
      | some f =>
        rw [n] at d
        dsimp only [Option.elim] at d
        split at d <;> rename_i t
        · exact (hf.2 i c).elim (fun q => h.empty.1 w r₀ (by rw [d, q]; rfl) B) fun q => h.begin o hd w r₀ ho (d.trans (ha q)) B
        · exact fun m => begin_spared ((at_ok (hJ.begin s w salts rooms) e).2 S (hu ▸ hs)) m fun q =>
            (held f n i c _ t).elim (fun z => q.2 (d.trans z)) fun z => q.1 ((congrArg List.length d).trans z)
    rcases r₀ with z | a
    · exact ok_spared p.1
    · cases a <;> exact err_spared p.1 s₀
  committed k u z c m v hk hu hz hs hb := by
    obtain ⟨a, B⟩ := seated_begun hs
    refine spec_mono (hF.committed k u v hk) fun ⟨r, k'⟩ p => turn_spared p hz fun hf ⟨w, h1, h2⟩ => inner_spared h2 ?_ fun _ _ q => ok_spared q.1
    exact (slot_brought hu hf hb h1 rfl).elim (h.committed z c m w hs) fun e => (h.empty.2.1 z a w B e).1
  beside k u z w m l b hk hu hz hs ha := by
    obtain ⟨a, B⟩ := seated_begun hs
    refine spec_mono (hF.pair k u l b hk) fun ⟨r, k'⟩ ⟨p1, p2⟩ => ?_
    by_cases c : ∀ i j q, ¬ u.Early O g l (bytes b.val) i j q
    · exact refused_spared (p1 c).1
    push_neg at c
    obtain ⟨i', j, q, c⟩ := c
    obtain ⟨q', v, -, hq, ev, p⟩ := p2 i' j q c z hz
    obtain ⟨R1, R2⟩ := (Hosted.requests φ ℓ κ).1 x y i S h z l q' v hq
    refine inner_spared p ?_ fun _ _ t => ok_spared t.1
    by_cases n : l.val = i.val + 1
    swap; · exact spec_mono (R2 a B (.inr (.inl n))) fun _ t => t.1
    obtain rfl : i' = i := Fin.ext (by have := c.2.2.2.1; omega)
    rcases c.2.2.2.2.2 with e | e
    · refine spec_mono (R2 a B (.inl ?_)) fun _ t => t.1
      rw [ev, show b.val = [] from bytes_injective e]; rfl
    · obtain ⟨w', rfl, e'⟩ := ha n e
      exact spec_mono (R1 w' m hs (by rw [ev, bytes_drop, e']) n) fun _ t => t.1
  revealed k u z w m v hk hu hz hs np hb := by
    obtain ⟨a, B⟩ := seated_begun hs
    exact revealed_other hF hk hz np fun hf c f h1 e =>
      (slot_brought hu hf hb h1 e).elim (h.revealed z w m c hs) fun e => (h.empty.2.1 z a c B e).2.1
  paired k u z own m m' v hk hu hz hs hp hb := by
    obtain ⟨a, B⟩ := seated_begun hs
    obtain ⟨c1, c2⟩ := both_cut hJ hs own m m' rfl
    refine revealed_peer hF hk hz hp fun hf => ?_
    rcases brought hf hb hp.1 with e | e <;> rw [e]
    · refine ⟨c1, fun c f h1 d => (held_slot (i := i) hu h1).elim (fun e => (h.empty.2.1 z a c B e).2.1) fun e => ?_⟩
      exact h.paired z own m m' c hs (by rw [e.2, d, c2])
    · exact ⟨by simp, fun c f h1 d => (h.empty.2.1 z a c B ((held_slot (i := i) hu h1).elim id fun e => e.2.trans d)).2.1⟩
  signed k u z m v hk hu hz hs hb := by
    obtain ⟨a, B⟩ := seated_begun hs
    refine spec_mono (hF.signed k u v hk) fun ⟨r, k'⟩ p => turn_spared p hz fun hf ⟨w, h1, h2⟩ => inner_spared h2 ?_ fun _ _ q => ok_spared q.1
    exact (slot_brought hu hf hb h1 rfl).elim (h.signed z m w hs) fun e => (h.empty.2.1 z a w B e).2.2
  mute k u z a v hk hu hz B hb := by
    refine ⟨spec_mono (hF.committed k u v hk) fun ⟨r, k'⟩ p => turn_spared p hz fun hf ⟨w, h1, h2⟩ => inner_spared h2 ?_ fun _ _ q => ok_spared q.1, ?_,
      spec_mono (hF.signed k u v hk) fun ⟨r, k'⟩ p => turn_spared p hz fun hf ⟨w, h1, h2⟩ => inner_spared h2 ?_ fun _ _ q => ok_spared q.1⟩
    · exact (h.empty.2.1 z a w B ((slot_brought hu hf hb h1 rfl).elim id id)).1
    · by_cases hp : u.Peer i
      · refine revealed_peer hF hk hz hp fun hf => ?_
        rw [(brought hf hb hp.1).elim id id]
        exact ⟨by simp, fun c f h1 d => (h.empty.2.1 z a c B ((held_slot (i := i) hu h1).elim id fun e => e.2.trans d)).2.1⟩
      · exact revealed_other hF hk hz hp fun hf c f h1 e => (h.empty.2.1 z a c B ((slot_brought hu hf hb h1 e).elim id id)).2.1
    · exact (h.empty.2.1 z a w B ((slot_brought hu hf hb h1 rfl).elim id id)).2.2
  unasked k u z a l b hk hz B hn := by
    refine spec_mono (hF.pair k u l b hk) fun ⟨r, k'⟩ ⟨p1, p2⟩ => ?_
    by_cases c : ∀ i j q, ¬ u.Early O g l (bytes b.val) i j q
    · exact refused_spared (p1 c).1
    push_neg at c
    obtain ⟨i', j, q, c⟩ := c
    obtain ⟨q', v, -, hq, ev, p⟩ := p2 i' j q c z hz
    refine inner_spared p (spec_mono (((Hosted.requests φ ℓ κ).1 x y i S h z l q' v hq).2 a B ?_) fun _ t => t.1) fun _ _ t => ok_spared t.1
    by_cases n : l.val = i.val + 1
    swap; · exact .inr (.inl n)
    obtain rfl : i' = i := Fin.ext (by have := c.2.2.2.1; omega)
    refine .inl ?_
    rw [ev, show b.val = [] from bytes_injective (c.2.2.2.2.2.resolve_right (hn n))]; rfl
end Rime.Tie.OpenTie.Face
