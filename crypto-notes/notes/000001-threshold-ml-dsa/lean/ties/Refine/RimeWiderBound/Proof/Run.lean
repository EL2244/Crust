import Refine.RimeWiderBound.Proof.Keys
/-! # Key generation and CheckRecord -/
noncomputable section
namespace Refine.RimeWider.Bound
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Rime (xorBytes)
open Keys (need_pos need_neg try_gives residual_eq)
open Desks (try_ok try_err passed_on ok_bind err_bind)
open Describing
open Ends (bind_ok)

variable {φ : Fns}
theorem relabel_twice {ρ σ : Row} (h : ρ ∈ rows) (b : Bytes) : relabel φ σ (relabel φ ρ b) = relabel φ σ b := by
  unfold relabel
  rw [List.drop_left' (by rw [List.length_append, (tame h).title.1, Row.digest, Session.H_length])]
theorem relabel_self {ρ : Row} {b : Bytes} (h1 : b.take 5 = ρ.title) (h2 : part b 5 64 = ρ.digest φ) : relabel φ ρ b = b := by
  rw [relabel, ← h1, ← h2, part, show 69 = 5 + 64 from rfl, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
theorem relabel_take {ρ : Row} (h : ρ ∈ rows) (b : Bytes) : (relabel φ ρ b).take 5 = ρ.title := by
  rw [relabel, List.append_assoc]; exact List.take_left' (tame h).title.1
theorem title_mark {b : Bytes} {σ : Row} (h : rowOf b = .ok σ.mark) (e : Row.named ((plain b).take 5) = some σ) : b.take 5 = σ.mark.title := by
  obtain ⟨_, k, -⟩ := bind_ok h
  obtain ⟨x, hx, k⟩ := Ends.need_ok k
  have t := (named_some e).2
  cases b <;> cases hx
  have f : σ.tag = 1 ∨ σ.tag = 2 := by rw [nine_tag (named_nine e)]; exact (Rows.form_test (named_some e).1).imp (·.1) (·.1)
  have m : σ.mark.tag = σ.tag + 128 := by rw [nine_tag (named_nine e)]; rfl
  unfold Row.title at t ⊢
  simp only [plain, List.flatMap_cons, show ∀ n, le 1 n = [Fin.ofNat 256 n] from fun n => by simp [le], List.take_succ_cons, List.cons_append, List.nil_append, List.cons.injEq] at t ⊢
  refine ⟨?_, t.2.symm⟩
  rw [m, ← sub_add_cancel x 128, ← t.1]
  rcases f with f | f <;> rw [f] <;> rfl
theorem read_ok' {b : Bytes} {d : Description} (h : read φ b = .ok d) : d.bound = true := by
  iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
  cases h; rfl
theorem record_mark {ρ : Row} (h : ρ ∈ rows) (rho t phi salt origin digests) :
    record φ ρ.mark rho t phi salt origin digests = relabel φ ρ.mark (record φ ρ rho t phi salt origin digests) := by
  unfold relabel record
  simp only [List.append_assoc]
  rw [← List.append_assoc ρ.title, List.drop_left' (by rw [List.length_append, (tame h).title.1, Row.digest, Session.H_length])]; rfl
theorem part_relabel {ρ σ : Row} (h : σ ∈ rows) (b : Bytes) {a : ℕ} (ha : 69 ≤ a) (n : ℕ) : part (relabel φ σ b) a n = part b a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [part, part, ← List.drop_drop, ← List.drop_drop, relabel,
    List.drop_left' (by rw [List.length_append, (tame h).title.1, Row.digest, Session.H_length])]
/-- A record that passes on a row passes with the mark. -/
theorem on_mark {ρ : Row} (h : ρ ∈ nine) {b : Bytes} (h1 : b.take 5 = ρ.title) (h2 : part b 5 64 = ρ.digest φ) (l : 69 ≤ b.length) :
    Group.on φ ρ.mark (relabel φ ρ.mark b) = (fun _ => ⟨ρ.mark, relabel φ ρ.mark b⟩) <$> Group.on φ ρ b := by
  have m := nine_mark h
  have l5 := (tame m).title.1
  have l64 : (ρ.mark.digest φ).length = 64 := Session.H_length ..
  have e1 : part (relabel φ ρ.mark b) 5 64 = ρ.mark.digest φ := by
    rw [relabel, part, List.append_assoc, List.drop_left' l5, List.take_left' l64]
  have e2 : (relabel φ ρ.mark b).length = b.length := by simp [relabel, l5, l64]; omega
  rw [on_eq, on_eq]
  simp only [Ports.Readable, relabel_take m, e1, e2, h1, h2, true_and, Group.pk, part_relabel (ρ := ρ) m b le_rfl]
  split_ifs with c d d <;> first | rfl | exact absurd c d | exact absurd d c

variable [rime_wider.Bound] (hX : Computes φ)
include hX
theorem keys_spec (b : Slice U8) (hF : Served φ (plain (bytes b.val))) :
    keygen.bound.keys b ⦃ (Gives (IsKeys φ) · (read φ (bytes b.val))) ⦄ := by
  unfold keygen.bound.keys read
  refine spec_bind (named_spec' b) fun r hr => ?_
  obtain ⟨x, ρ, rfl, e, hx⟩ | ⟨e, rfl, k'⟩ := hr.cases
  swap
  · rw [k']; simp only [try_err, passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
  obtain ⟨σ, e1, rfl⟩ := row_of e
  have h9 := named_nine e1
  rw [e, try_ok, bind_tc_ok, ok_bind, bytes_length, plain_mark h9]
  dsimp only
  step as ⟨n, en⟩
  split <;> rename_i c
  · rw [need_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  have l : 69 ≤ b.val.length := by scalar_tac
  rw [need_pos l, ok_bind]
  step as ⟨n', en'⟩
  refine spec_bind (range_part b 5#usize n' (n := 64) (by simp [en']) (by omega)) fun s es => spec_bind (digest_spec hx hX) fun a ea => ?_
  rw [array_full, bind_tc_ok, slice_ne, bind_tc_ok]
  have same : s.val = a.to_slice.val ↔ part (bytes b.val) 5 64 = σ.mark.digest φ := by
    rw [← bytes_inj, to_slice_val, ea, es, bytes_part]; rfl
  split <;> rename_i d
  · rw [need_neg fun k => by simp [same.2 k] at d]; exact (spec_ok _).2 rfl
  have dg := same.1 (by simpa using d)
  rw [need_pos dg, ok_bind]
  refine spec_bind (to_vec_spec b) fun v ev => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (unmarked_spec hx) fun y hy => spec_bind (relabel_spec hX _ hy (show 69 ≤ v.val.length by rwa [ev])) fun t et => ?_
  rw [plain_mark h9, show v.slice.val = b.val from ev] at et
  refine spec_bind (setup_keys_spec hX _ fun ρ' k => ?_) fun r hr => ?_
  · rw [deref_val, vec_mk_val, et, relabel_take (nine_rows h9), (tame (nine_rows h9)).title.2 h9] at k
    cases k; exact hF σ e1
  rw [deref_val, vec_mk_val, et] at hr
  obtain ⟨z, D, rfl, e2, hz⟩ | ⟨w, rfl, k'⟩ := hr.cases
  swap
  · rw [k']; simp only [try_err, passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
  rw [e2, try_ok, bind_tc_ok]
  refine spec_bind (hX.description b) fun did ed => (spec_ok _).2 ⟨hz.row, hz.read, hz.fills, ?_, hz.description⟩
  have eD : D.ρ = σ := by
    have k := e2
    unfold Description.read at k
    rw [relabel_take (nine_rows h9), (tame (nine_rows h9)).title.2 h9] at k
    obtain ⟨_, -, k⟩ := bind_ok k
    obtain ⟨_, ⟨⟩, k⟩ := bind_ok k
    iterate 3 obtain ⟨_, -, k⟩ := bind_ok k
    cases k; rfl
  show bytes did.val = φ.H _ [relabel φ D.ρ.mark D.bytes]
  rw [ed, (described e2).1, eD, relabel_twice (nine_rows h9), relabel_self (title_mark e e1) dg]; rfl
theorem describe_spec'' {x : params.Row} {ρ : Row} (h : IsRow x ρ) (hn : ρ ∈ nine) (hF : Fills φ ρ) (e : Values) :
    keygen.bound.describe x e ⦃ (Gives Same · (describe φ ρ (owned e.val))) ⦄ := by
  obtain ⟨y, ey, hy⟩ := marked_spec h hn
  unfold keygen.bound.describe describe
  refine spec_bind (describe_spec hX hF e h hn) fun r hr => ?_
  obtain ⟨v, z, rfl, e1, k⟩ | ⟨w, rfl, k'⟩ := hr.cases
  swap
  · rw [k']; simp only [try_err, passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
  have l : 69 ≤ z.length := by
    iterate 2 obtain ⟨_, -, e1⟩ := bind_ok e1
    obtain ⟨d, e2, e1⟩ := bind_ok e1
    cases e1
    rw [(described e2).1, (described e2).2.2.1]; omega
  simp only [e1, try_ok, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, ey]
  refine spec_bind (relabel_spec hX _ hy (Dealer.same_length k ▸ l)) fun t et => (spec_ok _).2 ?_
  exact et.trans (congrArg _ k)
theorem certify_spec {x : keygen.KeyGen} {u : Run} (h : IsRun φ x u) (hb : u.d.bound = true) (h7 : x.round = 7#u8) (b : Slice U8)
    {R : Links} (e₁ : R.run = IsRun φ) : keygen.bound.certify x b ⦃ (Gives (next R) · (u.reply φ (bytes b.val))) ⦄ := by
  have r7 : u.round = 7 := by rw [← h.round.1, h7]; rfl
  have h9 : u.d.ρ ∈ nine := (described_nine h.core.setup.read).1
  have hρ := nine_rows h9
  rw [reply_eq]
  unfold keygen.bound.certify
  refine spec_bind (h7 ▸ split_spec hX h b) fun r k => ?_
  obtain ⟨v, _, rfl, e, c, -⟩ | ⟨e, rfl, k'⟩ := k.cases
  swap
  · rw [k']; simp only [try_err, passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
  rw [e, ok_bind, try_ok, bind_tc_ok, Run.after, if_neg (by omega), r7]
  refine spec_bind (hX.view x.view 7#u8 b) fun a ha => ?_
  obtain ⟨w, hw⟩ : ∃ w : Run, w = { u with replies := u.replies ++ [bytes b.val] } := ⟨_, rfl⟩
  have wd : w.d = u.d := by rw [hw]
  have wr : w.round = 8 := by rw [hw]; unfold Run.round at r7 ⊢; simp; omega
  have ev : bytes a.val = w.view φ 7 := by
    have ln : u.replies.length = 6 := by unfold Run.round at r7; omega
    have last : w.replies[6]! = bytes b.val := by rw [hw, ← ln]; simp
    rw [ha, Run.view, last, hw, view_append u _ (by omega), h.view, r7]; rfl
  have ready : Ready φ { x with view := a } w 7 v.deref.val :=
    ⟨by rw [hw, ← r7]; exact (h.core.append _).with x.round a x.body u.mine, wr, ev, by rw [deref_val, hw, ← r7]; exact c⟩
  rw [← hw]
  rw [← wd] at hb h9 hρ
  have row : w.d.row = w.d.ρ.mark := by rw [Description.row, hb]; rfl
  have rcd : w.record φ = relabel φ w.d.ρ.mark (w.recordOn φ w.d.ρ) := by rw [record_on, row]; exact record_mark hρ ..
  have hc := ready.core
  have ⟨_, e2, _⟩ := hc.toss (by omega)
  have l69 : (w.d.ρ.title ++ w.d.ρ.digest φ).length = 69 := by rw [List.length_append, (tame hρ).title.1, Row.digest, Session.H_length]
  have p12 : (w.recordOn φ w.d.ρ).take 5 = w.d.ρ.title ∧ (part (w.recordOn φ w.d.ρ) 69 1952).take 32 = w.rho φ :=
    Late.record_parts hρ (by rw [← e2]; simp) _ _ _ _ _
  have p1 := p12.1
  have p2 := p12.2
  have ⟨p3, p4⟩ : part (w.recordOn φ w.d.ρ) 5 64 = w.d.ρ.digest φ ∧ 69 ≤ (w.recordOn φ w.d.ρ).length := by
    simp only [Run.recordOn, record, List.append_assoc]
    exact ⟨by rw [part, List.drop_left' (tame hρ).title.1]; exact List.take_left' (Session.H_length ..),
      by rw [← List.append_assoc, List.length_append, l69]; omega⟩
  have on := on_mark (b := w.recordOn φ w.d.ρ) h9 p1 p3 p4
  obtain ⟨G, hG⟩ : ∃ G : Group, G = ⟨w.d.ρ.mark, relabel φ w.d.ρ.mark (w.recordOn φ w.d.ρ)⟩ := ⟨_, rfl⟩
  have asm (i sd) : assemble φ G i sd = (fun a => { a with g := G }) <$> assemble φ ⟨w.d.ρ, w.recordOn φ w.d.ρ⟩ i sd := by
    have s : G.salt = Group.salt ⟨w.d.ρ, w.recordOn φ w.d.ρ⟩ := by
      rw [hG]; exact part_relabel (ρ := w.d.ρ) (nine_mark h9) _ (by unfold Group.tail; omega) _
    subst hG
    have ex : expanded φ ⟨w.d.ρ.mark, relabel φ w.d.ρ.mark (w.recordOn φ w.d.ρ)⟩ i sd = (fun a => { a with
        g := ⟨w.d.ρ.mark, relabel φ w.d.ρ.mark (w.recordOn φ w.d.ρ)⟩ }) <$> expanded φ ⟨w.d.ρ, w.recordOn φ w.d.ρ⟩ i sd := by
      simp only [expanded, _root_.map_bind, LawfulApplicative.map_pure, s]; rfl
    unfold assemble
    rw [ex]
    rcases e : expanded φ ⟨w.d.ρ, w.recordOn φ w.d.ρ⟩ i sd with _ | p
    · rfl
    obtain ⟨g, j, p1, p2, p3⟩ := p
    obtain rfl : g = _ := Ends.expanded_group e
    show (need _ _ >>= _) = _ <$> (need _ _ >>= _)
    unfold need
    split_ifs with c d d <;> first | rfl | exact absurd c d | exact absurd d c
  have eighth : w.eighth φ = (do
      blame w.d.ρ.parties (w.Opens φ)
      assemble φ (← Group.on φ w.d.ρ (w.recordOn φ w.d.ρ)) w.i ((w.held φ).flatMap w.seeds)) >>= fun a =>
        pure ({ w with signer := some { a with g := G } }, []) := by
    unfold Run.eighth
    rw [rcd, row, on, ← hG, LawfulMonad.bind_assoc]
    refine _root_.bind_congr fun _ => ?_
    rcases e : Group.on φ w.d.ρ (w.recordOn φ w.d.ρ) with _ | g
    · rfl
    rw [(on_ok e).1]
    show assemble φ G _ _ >>= _ = assemble φ _ _ _ >>= _
    rw [asm]
    cases assemble φ ⟨w.d.ρ, w.recordOn φ w.d.ρ⟩ w.i _ <;> rfl
  refine spec_bind (load_plain hX _ ready) ?_
  rintro ⟨r1, x1⟩ k
  rw [show w.step φ 7 = w.eighth φ from rfl, eighth]
  obtain ⟨y, p, rfl, e, y0, rc, kid, z, rfl, er, -, hz⟩ | ⟨e, rfl, k'⟩ := Gives.cases k
  swap
  · rw [k']; simp only [uncurry_apply_pair, try_err, bind_tc_ok, passed_on]; exact (spec_ok _).2 rfl
  have ⟨onG, pg⟩ : Group.on φ w.d.ρ.mark (relabel φ w.d.ρ.mark (w.recordOn φ w.d.ρ)) = .ok G ∧ p.g.ρ = w.d.ρ := by
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨g, eg, e⟩ := bind_ok e
    exact ⟨by rw [on, eg, hG]; rfl, by rw [Ends.assemble_group e, (on_ok eg).1]⟩
  obtain ⟨m, em, hm⟩ := marked_spec hc.setup.row h9
  rw [e, ok_bind]
  simp only [uncurry_apply_pair, try_ok, bind_tc_ok, em, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (relabel_spec hX _ hm (show 69 ≤ rc.val.length by rwa [← bytes_length, er])) fun t et => ?_
  rw [show bytes rc.slice.val = _ from er] at et
  refine spec_bind (read_row_spec hX (show Fills φ w.d.ρ.mark from hc.setup.fills) _ hm) fun r k => ?_
  rw [deref_val, vec_mk_val, et, onG] at k
  obtain ⟨g', _, rfl, ⟨⟩, hg⟩ | ⟨_, _, ⟨⟩⟩ := k.cases
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (hX.kid _ _ _ _) fun kid' ek => ?_
  have hz' : IsSigner φ { z with g := g' } { p with g := G } := by
    obtain ⟨⟨⟨⟨_, h2, h3⟩, ⟨⟨a1, a2, a3⟩, a4, a5⟩, h5⟩, h6⟩, h7'⟩ := hz
    unfold Signer.Checked Signer.rest at h7'
    rw [pg] at h2 h3 a1 a2 a3 a4 a5 h7'
    subst hG
    exact ⟨⟨⟨⟨hg, h2, h3⟩, ⟨⟨a1, a2, a3⟩, a4, a5⟩, h5⟩, h6⟩, h7'⟩
  have core := hc.eight (rc := ⟨t⟩) (kid := kid') (et.trans rcd.symm) (by
    rw [ek, hc.setup.did, hc.first (by omega), e2, hg.gid, hG, rcd, Description.kid, Group.pk,
      part_relabel (ρ := w.d.ρ) (nine_mark h9) _ le_rfl, p2]; rfl) hz'
  refine spec_bind (entry_spec hX (w := { w with signer := some { p with g := G } }) (show Core φ _ _ w.round by
    rw [wr]; exact core.with 8#u8 a x.body w.mine) 8#u8 ⟨wr.symm, rfl, by decide⟩ ?_ y (by simp [y0])) ?_
  · show bytes a.val = Run.view φ _ (w.round - 1)
    rw [wr]; exact ev.trans (view_same (u := w) (u' := { w with signer := some { p with g := G } }) rfl rfl 7).symm
  rintro ⟨r2, x2⟩ k
  rw [y0] at k
  obtain ⟨m, t, rfl, e, k1, k2⟩ | ⟨e, rfl, k'⟩ := Gives.cases k
  · erw [ok_bind, e]
    simp only [uncurry_apply_pair, try_ok, bind_tc_ok]
    exact (spec_ok _).2 (And.intro (show R.run x2 t.1 from e₁ ▸ k1) k2)
  · erw [ok_bind, k']; simp only [uncurry_apply_pair, try_err, bind_tc_ok, passed_on]; exact (spec_ok _).2 rfl
theorem on_reply_spec' {x : keygen.KeyGen} {u : Run} (h : IsRun φ x u) (hb : u.d.bound = true) (b : Slice U8) {R : Links}
    (e₁ : R.run = IsRun φ) (e₃ : R.signer = IsSigner φ) :
    keygen.bound.KeyGen.on_reply x b ⦃ (Gives (Hears x (next R)) · (u.onReply φ (bytes b.val))) ⦄ := by
  unfold keygen.bound.KeyGen.on_reply Run.onReply
  refine spec_bind (Heads.fits_spec hX h b) fun r k => ?_
  generalize u.tests φ (bytes b.val) = t at k
  cases t with
  | error w => obtain ⟨e, rfl, k⟩ := k; exact (spec_ok _).2 ⟨rfl, k⟩
  | ok _ =>
    subst k
    dsimp only
    split <;> rename_i c
    · refine spec_bind (certify_spec hX h hb c b e₁) fun r k => ?_
      obtain ⟨v, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
      · rw [e]; simp only [try_ok, bind_tc_ok]; exact (spec_ok _).2 k
      · rw [k']; simp only [try_err, passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
    · refine spec_bind (reply_spec hX e₁ e₃ h (fun _ k => c (UScalar.eq_of_val_eq (h.round.1.trans k))) b) fun r k => ?_
      obtain ⟨v, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
      · rw [e]; simp only [try_ok, bind_tc_ok]
        cases v <;> cases z <;> first | exact k.elim | exact (spec_ok _).2 k
      · rw [k']; simp only [try_err, passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
theorem check_spec (d record certificate : Slice U8) (hd : Served φ (plain (bytes d.val))) : keygen.bound.check_record d record certificate
    ⦃ (Gives (IsGroup φ) · (checkRecord φ (bytes d.val) (bytes record.val) (bytes certificate.val))) ⦄ := by
  unfold keygen.bound.check_record checkRecord
  refine spec_bind (keys_spec hX _ hd) fun r hr => ?_
  obtain ⟨x, s, rfl, e1, h⟩ | ⟨w, rfl, e1⟩ := hr.cases
  swap
  · rw [e1]; simp only [try_err, passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
  obtain ⟨m, em, hm⟩ := marked_spec h.row (described_nine h.read).1
  rw [e1, ok_bind, ← bind_pure (s.check ..)]
  simp only [try_ok, bind_tc_ok, em]
  exact spec_bind (checked_spec hX h (by rwa [Description.row, read_ok' e1]) record certificate) fun r hr =>
    try_gives hr (fun _ _ k => (spec_ok _).2 (show Gives _ (.Ok _) (.ok _) from k)) residual_eq
theorem keyClaims {R : Links} (e₀ : R.group = IsGroup φ) (e₁ : R.run = IsRun φ) (e₂ : R.relay = IsRelay φ) (e₃ : R.signer = IsSigner φ)
    (e₄ : R.limited = IsLimited φ) : KeyClaims φ R where
  group b hF := e₀ ▸ read_spec' hX b hF
  deal _ _ e s h hn hF := deal_spec' hX h hn hF e s
  untested x s i record e parcel h := by
    have m : named.bound.marked x = ok (.Err .Refused) := by simp [named.bound.marked, h]
    simp only [named.bound.Signer.load, named.bound.Signer.load_checking, m, bind_tc_ok, try_err, residual_eq, implies_true, and_self]
  load _ _ s i record e parcel h hn hF :=
    ⟨e₃ ▸ load_spec' hX h hn hF s i record e parcel, e₄ ▸ checking_spec hX h hn hF s i record e parcel⟩
  describe _ _ e h hn hF := describe_spec'' hX h hn hF e
  relay d hF := by
    unfold keygen.bound.relay
    rw [e₂]
    refine spec_bind (keys_spec hX d hF) fun r hr => ?_
    obtain ⟨x, s, rfl, e1, h⟩ | ⟨w, rfl, e1⟩ := hr.cases
    swap
    · rw [e1]; simp only [try_err, passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
    rw [e1, try_ok, bind_tc_ok]
    refine spec_bind (Lengths.listed_spec hX h) fun y ⟨hy, _⟩ => ?_
    obtain ⟨m, em, hm⟩ := marked_spec hy.row (described_nine h.read).1
    simp only [try_ok, bind_tc_ok, em]
    exact spec_bind (Relaying.on_spec hy (by rwa [Description.row, read_ok' e1])) fun z hz => (spec_ok _).2 hz
  start s i d fresh hF := by
    unfold keygen.bound.KeyGen.start start
    refine spec_bind (keys_spec hX d hF) fun r hr => try_gives hr (fun _ _ k => ?_) residual_eq
    refine spec_bind (Lengths.listed_spec hX k) fun _ ⟨h, _⟩ => ?_
    rw [e₁, ← bind_pure (Run.begin ..)]
    exact spec_bind (begin_spec hX h s i fresh) fun r hr => try_gives hr (fun _ _ k => (spec_ok _).2 (show Gives _ (.Ok _) (.ok _) from k)) residual_eq
  reply x u b h hb := on_reply_spec' hX (e₁ ▸ h) hb b e₁ e₃
  check d record certificate hd := e₀ ▸ check_spec hX d record certificate hd
  shows x g h := by
    rw [e₀] at h
    exact ⟨(spec_ok _).2 (by simpa using h.pk), (spec_ok _).2 h.gid, by
      simpa only [named.bound.Group.row, group.Group.impl.row, bind_tc_ok] using unmarked_spec h.row⟩
end Refine.RimeWider.Bound
