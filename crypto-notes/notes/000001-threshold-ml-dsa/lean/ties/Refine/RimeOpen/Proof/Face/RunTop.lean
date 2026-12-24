import Refine.RimeOpen.Proof.Face.Run
/-! # Each call keeps the premises on sparing -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} [X : rime.Ext]
  {x : OpenSigner} {y : group.Group} {a : Held (G φ κ)} {S : SignerSet (G φ κ)} {u : Table ℓ} {z : OpenSession} {s s' : Seat}
  {R : Links φ κ} {J : OpenSession → Record φ κ → Prop} {F : OpenCoordinator → Table ℓ → Prop} (hℓ : ℓ ∈ lines) (hS : Signs O R x.x g a)
  (hJ : Judges O g J y) (sound : ∀ k c m r s, φ.sign k c m r = some s → φ.verify (φ.pub k) c m s) (listed : g.vs a.i = some (φ.pub a.ks))
  (D : DeskFace O g J F y) {k k' : OpenCoordinator} (hk : F k u) (h : Keeps O g x y a.i u s)
  (hX : Computes φ O) (hg : dig x.x.g.gid = g.gid) (hi : x.x.share.i.val = number a.i)
omit X in
theorem slot_set (hu : u.signers = S.1) (v j) : u.slot v j = entry v (listOf S.1) j := by rw [Table.slot, hu]
/-- A value that an inner call took from party i is the value at its place. -/
theorem taken (hu : u.signers = S.1) {w : Slice Text} {f i} (hw : u.Holds w f) (n : slot S w.val i ≠ []) : slot S w.val i = f i :=
  ((held_slot hu hw).resolve_left n).2
include hℓ D hk in
/-- A due value that is not empty is the reply of the seat. -/
theorem reply_of {v : Slice Text} {step} (hb : Brought y a.i k s v) (hf : u.Fits O g v.val) (mem : a.i ∈ u.signers) (d : DueAt a.i u step)
    (n : u.value v.val a.i ≠ []) : ∃ m ∈ s.reply, u.value v.val a.i = (bytes m.val).drop 64 := by
  rw [due_value d] at n ⊢
  obtain ⟨m, hm, e⟩ := brought_of hℓ D hk hb ((hf.2 _ mem).resolve_left fun e => n (by rw [e]; rfl))
  exact ⟨m, hm, by rw [e]⟩
include D hk h
theorem forget_keeps {p} (e : k.forget p = ok k') : ∃ u', F k' u' ∧ Keeps O g x y a.i u' s := by
  refine ⟨_, at_ok (D.forget k u p hk) e, h.idle, fun z hz => ?_⟩
  replace hz : u.batch = some z := hz
  obtain ⟨S, o⟩ := h.runs z hz
  simp only [hz, Option.isSome_some, if_true]
  exact ⟨S, o.set, o.begun, o.quiet, by have := o.sits; cases s <;> exact this⟩
omit h in
theorem offer_keeps {names out q} (e : k.offer y names = ok (.Ok out, k')) (r : Hears x s .Offer q s') : ∃ u', F k' u' ∧ Keeps O g x y a.i u' s' := by
  have p := at_ok (P := fun r => _) (D.offer k u names hk) e
  change (if _ then _ else _) at p
  split_ifs at p with c
  · exact (not_refuses p.1).elim
  have nb := Option.not_isSome_iff_eq_none.1 (not_or.1 c).1
  refine ⟨_, p.2, fun _ => ?_, fun _ c => nomatch nb.symm.trans c⟩
  cases r with
  | mute => exact .inl rfl
  | offer e => obtain ⟨v, e, d⟩ := offer_ran e; exact .inr ⟨_, _, rfl, by rw [d.drop]; exact .first e⟩
omit h in
include hℓ hS hJ sound listed hX hg hi in
theorem begin_keeps {v salts out q} (hv : Roomy v) (e : k.begin y v salts = ok (.Ok out, k')) (hq : At a.i k out.val q) (r : Hears x s .Commit q s') :
    ∃ u', F k' u' ∧ Keeps O g x y a.i u' s' := by
  have p := at_ok (P := fun r => _) (D.begin k u v salts hk hv) e
  change (if _ then _ else _) at p
  split_ifs at p with c
  · exact (not_refuses p.1).elim
  obtain ⟨w, n, r₀, hw, hn, e₀, p⟩ := p
  rcases r₀ with ⟨z, req⟩ | b
  swap; · cases b <;> cases p.1
  obtain ⟨eo, p⟩ := p
  obtain rfl : req = out := (core.result.Result.Ok.inj eo).symm
  let T : SignerSet (G φ κ) := ⟨u.signers, signers_card hℓ (D.sound k u hk).1⟩
  have rooms : ∀ b ∈ w.val, Room b.val.length := fun b hb => by
    unfold Table.Holds at hw
    split_ifs at hw
    · obtain ⟨j, hj, ej⟩ := Opening.each_mem hw hb
      rw [← Rust.bytes_length, ← ej]
      exact Opening.value_room ((D.sound k u hk).2.2.2 (Option.not_isSome_iff_eq_none.1 (not_or.1 c).1)) hv ((mem_listOf ..).1 hj)
    · rw [hw] at hb; cases hb
  have B : Begins y T w (.Ok (z, req)) := ⟨n, salts, hn, rooms, e₀⟩
  replace hq := at_slot D hk hq
  refine ⟨_, p, keeps_open rfl (S := T) ⟨rfl, ⟨_, .begin B⟩, (by rintro _ ⟨⟩ _ ⟨⟩), ?_⟩⟩
  cases r with
  | mute => trivial
  | commit o e =>
    obtain ⟨_, o⟩ := offers_offered o
    obtain ⟨m, e, d⟩ := commit_ran e
    have p : Seated x.x y a.i T z _ := .begin o B hq e
    have big := Sess.big
    have len := (at_ok (commit_gives hℓ hS _ _ _ (.inl ⟨_, (offered hS o).2.choose_spec⟩)) e _ rfl).1
    exact ⟨by rw [d.drop]; exact p, ⟨_, rfl, _, rfl⟩, d.answers hX hg hi (by unfold Room; omega) (said_ne hℓ hS hJ sound listed p)
      (at_step hS hJ sound listed p).choose_spec.2.2.1 rfl (by rw [hq])⟩
include hℓ hS hJ sound listed
theorem committed_keeps {v} (hb : Brought y a.i k s v) (e : k.committed y v = ok (.Ok (), k')) : ∃ u', F k' u' ∧ Keeps O g x y a.i u' s.committed := by
  rcases turn_cases (at_ok (P := fun r => _) (D.committed k u v hk) e) with p | ⟨z, hz, hf, w, hw, p⟩
  · exact (not_refuses p.1).elim
  obtain ⟨out, z', e₀, -, p⟩ := inner_passed p
  obtain ⟨S, o⟩ := h.runs z hz
  refine ⟨_, p, keeps_open rfl ⟨o.set, o.begun.imp fun _ b => b.committed e₀, fun _ c => (nomatch c), ?_⟩⟩
  have p := o.sits
  cases s <;> try trivial
  obtain ⟨t, ht, rfl, mem, -⟩ := at_step hS hJ sound listed p.1
  have n := (passed (at_ok (P := fun r => _) (hJ.committed z t w ht) e₀)).2 _ mem
  have e := taken o.set hw n
  obtain ⟨_, ⟨⟩, d⟩ := reply_of hℓ D hk hb hf (o.set ▸ mem) p.2.1 (e ▸ n)
  exact .inl (p.1.committed (e.trans d) e₀)
include hX hg hi in
theorem reveal_keeps {ctx msg aud out q} (hm : Room ((msg : Slice U8).length + 2 ^ 22)) (e : k.reveal y ctx msg aud = ok (.Ok out, k'))
    (hq : At a.i k out.val q) (r : Hears x s .Reveal q s') : ∃ u', F k' u' ∧ Keeps O g x y a.i u' s' := by
  have p := at_ok (P := fun r => _) (D.reveal k u ctx msg aud hk hm) e
  change (if _ then _ else _) at p
  by_cases c : u.batch = none
  · exact (not_refuses ((if_pos c).mp p).1).elim
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 c
  obtain ⟨_, z', e₀, ⟨⟩, p'⟩ := inner_passed ((if_neg c).mp p z hz)
  obtain ⟨S, o⟩ := h.runs z hz
  replace hq := (at_slot D hk hq).trans (slot_set o.set ..)
  have room : Room ((entry out.val (listOf S.1) a.i).length + 8192) := by
    obtain ⟨t, ht, -⟩ := (D.sound k u hk).2.2.1 z hz
    exact entry_length (P := fun n => Room (n + 8192)) (by have := Sess.big; unfold Room; omega) (reveal_room hℓ hJ ht hm e₀) _
  replace hm : Room msg.length := by unfold Room at hm ⊢; omega
  refine ⟨_, p', keeps_open rfl ⟨o.set, o.begun.imp fun _ b => b.reveal hm e₀, (by rintro _ ⟨⟩ _ ⟨⟩), ?_⟩⟩
  have idle {c} (p : Sits O g x y a.i S u z (.idle c)) : Seated x.x y a.i S z (.idle c) := p.resolve_right fun ⟨_, _, p, q, _⟩ => by
    obtain ⟨t, ht, -, st⟩ := asked_step hS hJ sound listed p q
    exact not_refuses ((if_pos (.inr (by omega))).mp (at_ok (P := fun r => _) (hJ.reveal z t ctx msg aud ht hm) e₀)).1
  cases r with
  | mute => trivial
  | waits =>
    obtain ⟨b, hb⟩ := text_slice (i := a.i) out.val (listOf S.1)
    exact .inr ⟨z, b, idle o.sits, ⟨ctx, msg, aud, out, hm, e₀, hb⟩, by rwa [← hb, Rust.bytes_length] at room, _, rfl, by rw [hb, slot_set o.set]⟩
  | reveal e₁ e₂ =>
    obtain ⟨m, e₂, d⟩ := reveal_ran e₂
    have f : Framed x .Reveal _ m _ := ⟨_, (read_ran e₁).2, d⟩
    have p := (idle o.sits).reveal ⟨ctx, msg, aud, out, hm, e₀, hq⟩ (read_ran e₁).1 e₂
    rw [← hq, Rust.bytes_length] at room
    exact ⟨by rw [f.drop]; exact p, ⟨_, rfl, _, rfl⟩, f.answers hX hg hi (by simp only [Room, Slice.length] at room ⊢; omega) (said_ne hℓ hS hJ sound listed p)
      (o.set ▸ (at_step hS hJ sound listed p).choose_spec.2.2.1) rfl (by rw [hq, slot_set o.set])⟩
omit hS sound listed in
theorem beside_keeps {l : U16} {b : Slice U8} {out} (hl : l.val = a.i.val + 1) (hb : Comes y a.i k s (bytes b.val))
    (e : k.request_pair y l b = ok (.Ok out, k')) : ∃ u', F k' u' ∧ Keeps O g x y a.i u' s.shown := by
  obtain ⟨i, j, q, z, q', c, ⟨-, -, -, ei, ⟨w, hw, ⟨_, d⟩, -⟩, ans⟩, hz, -, -, ec, n, -, -, p⟩ := pair_parts hJ D hk e
  obtain rfl : i = a.i := Fin.ext (by omega)
  obtain ⟨S, o⟩ := h.runs z hz
  obtain ⟨m, hm, em⟩ := comes_of hℓ D hk hb (ans.resolve_left fun e => n (by rw [ec, show b.val = [] from bytes_injective e]; rfl))
  have val : bytes c.val = (bytes m.val).drop 64 := by rw [ec, bytes_drop, em]
  have r := o.sits
  cases s <;> cases hm
  · exact r.elim
  · cases due_clash r.2.1 hw d
  · refine ⟨_, p, keeps_open rfl ⟨o.set, o.begun, ?_, _, r.1, _, rfl, (if_pos rfl).trans (by rw [val])⟩⟩
    rintro _ ⟨⟩ b' e'
    cases (if_pos rfl).symm.trans e'
    exact .inr (.inl ⟨_, val ▸ r.1⟩)
  · obtain ⟨_, _, _, -, -, r, -⟩ := r; cases due_clash r hw d
  · cases due_clash r.2.1 hw d
include hX hg hi in
theorem pair_keeps {l : U16} {b : Slice U8} {out} (hl : l.val ≠ a.i.val + 1) (e : k.request_pair y l b = ok (.Ok out, k'))
    (r : Hears x s .Pair (bytes out.val) s') : ∃ u', F k' u' ∧ Keeps O g x y a.i u' s' := by
  obtain ⟨i, j, q, z, q', c, ⟨-, two, -, ei, ⟨w, hw, -, d⟩, -⟩, hz, eq, hq, -, -, e₁, len, p⟩ := pair_parts hJ D hk e
  have ne : a.i ≠ i := fun e => hl (by rw [ei, e])
  obtain ⟨S, o⟩ := h.runs z hz
  refine ⟨_, p, keeps_open rfl ⟨o.set, o.begun, (by rintro _ ⟨⟩ _ e'; cases (if_neg ne).symm.trans e'), ?_⟩⟩
  generalize eo : bytes out.val = qo at r
  cases r with
  | mute => trivial
  | @pair c₀ q₀ pp _ _ _ _ m e₂ e₃ =>
    obtain rfl : q₀ = out.deref := Slice.ext _ _ (bytes_injective (by rw [← eo, deref_val]))
    obtain ⟨m₀, e₃, dm⟩ := both_ran e₃
    have f : Framed x .Pair _ m₀ _ := ⟨_, (read_pair_ran e₂).2, dm⟩
    rcases o.sits with p | ⟨z₀, b₀, p, ask, room, w', hw', d'⟩
    · obtain ⟨t, ht, -, -, st⟩ := at_step hS hJ sound listed p
      exact (not_refuses ((if_pos (.inr (.inl (by simp [st, stepOf])))).mp (at_ok (hJ.pair z t l q' c ht hq) e₁))).elim
    obtain ⟨-, -, mem, -⟩ := asked_step hS hJ sound listed p ask
    have pick {n} (hn : n ∈ S.1) : n = i ∨ n = j := by rw [← o.set, two] at hn; simpa using hn
    obtain rfl : a.i = j := (pick mem).resolve_left ne
    cases (show u.waits = some w from hw).symm.trans hw'
    obtain rfl : q' = b₀ := Slice.ext _ _ (bytes_injective (eq.trans (Wait.due.inj (d.symm.trans d')).2))
    have A : Answers x.x y a.i S z₀ z c₀ c m₀ := ⟨q', l, out, _, _, _, _, _, _, ask, hq, e₁, (read_pair_ran e₂).1, e₃⟩
    obtain ⟨n, hn⟩ := number_of hℓ a.i
    obtain ⟨r, er, pr⟩ := spec_imp_exists (hJ.split n m₀.deref)
    split_ifs at pr
    · exact (at_ok ((fair hS hJ sound listed).split z₀ c₀ z c m₀ n p A) er (hn ▸ pr)).elim
    obtain ⟨⟨m₁, m₂⟩, rfl, p1, p2⟩ := pr
    have whole : bytes m₀.val = bytes m₁.val ++ bytes m₂.val := by rw [← bytes_append, p1, p2, List.take_append_drop, deref_val]
    refine ⟨_, _, _, f.drop.trans whole, p.pair A er, ⟨_, rfl, _, if_neg ne⟩, ?_, f.answers hX hg hi ?_ ?_ (o.set ▸ mem) rfl ((if_neg ne).trans (by rw [deref_val]))⟩
    · rintro _ ⟨⟩ n hn c
      exact if_pos ((pick hn).resolve_right c)
    · simp only [Room, Slice.length, deref_val, len] at room ⊢; omega
    · rw [whole]; exact fun e => said_ne hℓ hS hJ sound listed (p.pair A er) (List.append_eq_nil_iff.1 e).1
include hX hg hi in
theorem revealed_keeps {v out q} (hb : Brought y a.i k s v) (e : k.revealed y v = ok (.Ok out, k')) (hq : At a.i k out.val q) (r : Hears x s .Sign q s') :
    ∃ u', F k' u' ∧ Keeps O g x y a.i u' s' := by
  rcases turn_cases (at_ok (P := fun r => _) (D.revealed k u v hk) e) with p | ⟨z, hz, hf, p1, p2⟩
  · exact (not_refuses p.1).elim
  obtain ⟨S, o⟩ := h.runs z hz
  replace hq := at_slot D hk hq
  have full {w req z' m} (e₀ : OpenSession.revealed z y w = ok (.Ok req, z')) (p : Seated x.x y a.i S z m) :
      a.i ∈ S.1 ∧ ∀ j ∈ S.1, slot S w.val j ≠ [] := by
    obtain ⟨t, ht, rfl, mem, -⟩ := at_step hS hJ sound listed p
    exact ⟨mem, (passed (at_ok (P := fun r => _) (hJ.revealed z t w ht) e₀)).2⟩
  -- Party i is not the peer: it gets the inner request.
  have signs {w f req z'} {u' : Table ℓ} (hw : u.Holds w f) (ef : f a.i = u.value v.val a.i) (e₀ : OpenSession.revealed z y w = ok (.Ok req, z'))
      (eq : a.i ∈ S.1 → q = slot S req.val a.i) (set : u'.signers = u.signers) {w'} (hw' : u'.waits = some w') (d : w' a.i = .due .Sign (u.slot req.val a.i)) :
      Sits O g x y a.i S u' z' s' := by
    have done {b : Slice U8} {v m} (f : Framed x .Sign b v m) (mem : a.i ∈ S.1) (e : bytes b.val = slot S req.val a.i)
        (p : Seated x.x y a.i S z' (.sign (bytes v.val))) : Sits O g x y a.i S u' z' (.sign m) := by
      obtain ⟨t, ht, -⟩ := (D.sound k u hk).2.2.1 z hz
      obtain ⟨_, _, e₂, -, len⟩ := revealed_after hJ ht hℓ w
      cases ok_injective (e₀.symm.trans e₂)
      have room : Room ((slot S req.val a.i).length + 8192) :=
        entry_length (P := fun n => Room (n + 8192)) (by have := Sess.big; unfold Room; omega) (fun b hb => ((len _ rfl).2.2 b hb).2) _
      rw [← e, Rust.bytes_length] at room
      exact ⟨by rw [f.drop]; exact p, ⟨_, hw', _, d⟩, f.answers hX hg hi (by simp only [Room, Slice.length] at room ⊢; omega) (said_ne hℓ hS hJ sound listed p)
        (set ▸ o.set ▸ mem) hw' (by rw [d, e, slot_set o.set])⟩
    cases r with
    | mute => trivial
    | sign e₁ =>
      obtain ⟨m, e₁, dm⟩ := sign_ran e₁
      have p := o.sits
      obtain ⟨mem, n⟩ := full e₀ p.1
      have e := (taken o.set hw (n _ mem)).trans ef
      obtain ⟨_, ⟨⟩, d'⟩ := reply_of hℓ D hk hb hf (o.set ▸ mem) p.2.1 (e ▸ n _ mem)
      exact done dm mem (eq mem) (p.1.revealed (e.trans d') e₀ (eq mem) e₁)
    | last e₁ =>
      obtain ⟨m, e₁, dm⟩ := sign_ran e₁
      obtain ⟨m₀, p, w₁, h₁, d₁⟩ := o.sits
      obtain ⟨mem, n⟩ := full e₀ p
      refine done dm mem (eq mem) (p.revealed ((taken o.set hw (n _ mem)).trans (ef.trans ?_)) e₀ (eq mem) e₁)
      rw [Table.value, show u.waits = some w₁ from h₁, Option.elim_some, d₁]
  by_cases c : ∀ j, ¬ u.Peer j
  · obtain ⟨w, hw, p⟩ := p1 c
    obtain ⟨req, z', e₀, eo, p⟩ := inner_passed p
    exact ⟨_, p, keeps_open rfl ⟨o.set, o.begun.imp fun _ b => b.revealed e₀, (by rintro _ ⟨⟩ _ ⟨⟩),
      signs hw rfl e₀ (fun _ => by rw [hq, gives_ok eo, slot_set o.set]) rfl rfl rfl⟩⟩
  obtain ⟨j, hj⟩ := not_forall.1 c
  replace hj := not_not.1 hj
  have p := p2 j hj
  dsimp only at p
  by_cases short : 0 < (u.value v.val j).length ∧ (u.value v.val j).length < 4867
  · obtain ⟨_, -, ⟨⟩, -⟩ := (if_pos short).mp p
  obtain ⟨w, hw, p⟩ := (if_neg short).mp p
  obtain ⟨req, z', e₀, eo, p⟩ := inner_passed p
  refine ⟨_, p, keeps_open rfl ⟨o.set, o.begun.imp fun _ b => b.revealed e₀, ?_, ?_⟩⟩
  · rintro _ ⟨⟩ b e'
    dsimp only at e'
    split_ifs at e' with c
    subst c; cases e'
    by_cases n : u.value v.val a.i = []
    · exact .inl (by rw [n]; rfl)
    obtain ⟨m, hm, em⟩ := reply_of hℓ D hk hb hf hj.1 hj.2 n
    obtain ⟨w', hw', _, d⟩ := hj.2
    have r := o.sits
    cases s <;> cases hm
    · exact r.elim
    · cases due_clash r.2.1 hw' d
    · cases due_clash r.2.1 hw' d
    swap; · cases due_clash r.2.1 hw' d
    obtain ⟨own, m₁, m₂, e₁, r, -, held, -⟩ := r
    obtain ⟨mem, full⟩ := full e₀ r
    have cut := (both_cut hJ r own m₁ m₂ rfl).2
    have rest : (m₁ ++ m₂).drop 4867 = m₂ := by
      have := List.take_append_drop 4867 (m₁ ++ m₂)
      rw [cut] at this; exact List.append_cancel_left this
    rw [em, e₁, rest]
    refine .inr (.inr (r.paired ?_ (fun n hn c => ?_) e₀))
    · rw [taken o.set hw (full _ mem), Function.update_self, em, e₁, cut]
    · rw [taken o.set hw (full _ hn), Function.update_of_ne c, Table.value, show u.waits = some w' from hw', Option.elim_some, held w' hw' n hn c]
  by_cases c : a.i = j
  · subst c
    obtain ⟨w', hw', _, d⟩ := hj.2
    cases r with
    | mute => trivial
    | sign => cases due_clash o.sits.2.1 hw' d
    | last => obtain ⟨_, -, _, h₁, h₂⟩ := o.sits; cases (show u.waits = some w' from hw').symm.trans h₁; cases d.symm.trans h₂
  · refine signs hw (Function.update_of_ne c ..) e₀ (fun mem => ?_) rfl rfl (if_neg c)
    replace eo := gives_ok eo
    rw [hq, slot_of eo (o.set ▸ mem), Function.update_of_ne c, slot_set o.set]
omit hk h
include hX hg hi in
theorem kept (gy : dig y.gid = g.gid) (r : Attends x y a.i k s) : ∃ u, F k u ∧ Keeps O g x y a.i u s := by
  induction r with
  | start r e =>
    obtain ⟨u, hk⟩ := reached hJ D gy r
    exact ⟨u, hk, keeps_closed (Option.not_isSome_iff_eq_none.1 fun c => by rw [(D.shows _ u hk).2.2.1, c] at e; cases ok_injective e)⟩
  | drop _ ih => exact ih.imp fun _ h => ⟨h.1, h.2.drop⟩
  | forget _ e ih => obtain ⟨u, hk, h⟩ := ih; exact forget_keeps D hk h e
  | offer _ e _ r ih => obtain ⟨u, hk, -⟩ := ih; exact offer_keeps D hk e r
  | begin _ hv e q r ih => obtain ⟨u, hk, -⟩ := ih; exact begin_keeps hℓ hS hJ sound listed D hk hX hg hi hv e q r
  | committed _ b e ih => obtain ⟨u, hk, h⟩ := ih; exact committed_keeps hℓ hS hJ sound listed D hk h b e
  | reveal _ m e q r ih => obtain ⟨u, hk, h⟩ := ih; exact reveal_keeps hℓ hS hJ sound listed D hk h hX hg hi m e q r
  | beside _ l b e ih => obtain ⟨u, hk, h⟩ := ih; exact beside_keeps hℓ hJ D hk h l b e
  | pair _ l e r ih => obtain ⟨u, hk, h⟩ := ih; exact pair_keeps hℓ hS hJ sound listed D hk h hX hg hi l e r
  | revealed _ b e q r ih => obtain ⟨u, hk, h⟩ := ih; exact revealed_keeps hℓ hS hJ sound listed D hk h hX hg hi b e q r
  | signed _ e ih => obtain ⟨u, hk, -⟩ := ih; exact (signed_moved D hk e).imp fun _ h => ⟨h.1, keeps_closed h.2⟩
  | refused _ e ih => obtain ⟨u, hk, h⟩ := ih; exact ⟨u, (fails hJ D hk e).1 rfl, h⟩
  | ended _ e n ih => obtain ⟨u, hk, -⟩ := ih; exact ((fails hJ D hk e).2 n).imp fun _ h => ⟨h.1, keeps_closed h.2⟩
  | foreign _ n e ih => obtain ⟨u, hk, h⟩ := ih; exact ⟨u, foreign_same D hk (fun c => n (Aeneas.Std.Array.ext _ _ (Sess.dig_inj.2 (c.trans gy.symm)))) e ▸ hk, h⟩
omit X hℓ hS hJ sound listed D in
theorem attended : Attended := by
  intro _ φ ℓ hℓ κ O hX sound p d hp hd s b b' r r' x y i j hr hr' ev ep e1 e2 e3 ej k w h
  have K := (keys_relays hX hℓ hp d hd).1
  obtain ⟨-, -, a3⟩ := at_ok (K.recover s b) (recover_ran e1)
  obtain ⟨i', hi⟩ : ∃ i', Lists O p i' (key s) := by
    by_contra n; push_neg at n; exact not_refuses ((a3 r hr).1 n)
  obtain ⟨⟨g, a⟩, z1, z2, -⟩ := matches_ok ((a3 r hr).2 i' hi)
  obtain ⟨c1, c2⟩ := recover_parts hr (Option.filter_eq_some_iff.1 z1).1
  have y2 : IsGroup O p y g := by
    rcases e2 with e2 | e2
    · obtain ⟨g', y1, y2⟩ := matches_ok ((at_ok (K.check b') e2).2.2 r' hr')
      rw [OpenTie.run_check (h := hr), Option.ite_none_right_eq_some] at c1
      rw [OpenTie.run_check (h := hr'), Option.ite_none_right_eq_some] at y1
      obtain ⟨-, ⟨⟩⟩ := y1
      have : g = groupOf O (gidAt O p r') r'.publicValues := (Option.some.inj c1.2).symm.trans (by rw [gidAt, gidAt, ev, ep])
      exact this ▸ y2
    · exact at_ok (K.holds x.x g a z2).1 e2
  obtain rfl : a.i = i := Fin.ext (by have := at_ok (K.holds x.x g a z2).2 e3; simp only [number] at this; omega)
  have hS := signs hX (IsSigner.ready z2) (linksOf O) rfl rfl rfl rfl
  have hJ := judges hX ⟨IsGroup.keyed y2, y2.pk, y2.set, y2.expanded⟩
  obtain ⟨F, D, -⟩ := (faces φ ℓ hℓ κ O hX p d _ K).2 y g _ y2 hJ
  obtain ⟨u, hk, h⟩ := kept hℓ hS hJ sound c2 D hX (at_ok (K.shows _ _ (at_ok (K.holds _ _ _ z2).1 rfl)).2.1 rfl) (at_ok (K.holds _ _ _ z2).2 rfl)
    (at_ok (K.shows _ _ y2).2.1 rfl) h
  exact shielded hℓ hS hJ sound c2 D hk h
end Rime.Tie.OpenTie.Face
