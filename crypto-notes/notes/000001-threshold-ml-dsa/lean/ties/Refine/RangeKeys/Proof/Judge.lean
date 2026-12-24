import Refine.RangeKeys.Proof.Guards
import Refine.RangeKeys.Proof.Fronts
/-! # The judge, and lengths on all numbers -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label terms setNo)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem acquits {P : Prop} (n : ¬ P) : (ok false : Result Bool) ⦃ b => b = true ↔ P ⦄ :=
  (spec_ok _).2 ⟨fun c => by simp at c, fun c => absurd c n⟩

theorem sized_spec (h : GroupIs grp g) (x : judge.Complaint) :
    judge.Complaint.sized x grp ⦃ b => b = true ↔ (complaintOf x).Sized g ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  obtain ⟨a, ea, ha⟩ := times 64#usize 64 grp.n (by omega)
  unfold Complaint.Sized
  simp only [complaintOf, bytes_length, terms]
  unfold judge.Complaint.sized
  refine ite_spec (fun _ => acquits fun c => by have := mem_upto.1 c.1; scalar_tac) fun _ => ?_
  refine ite_spec (fun _ => acquits fun c => by have := mem_upto.1 c.1; scalar_tac) fun _ => ?_
  refine ite_spec (fun _ => acquits fun c => by have := mem_upto.1 c.2.1; scalar_tac) fun _ => ?_
  refine ite_spec (fun _ => acquits fun c => by have := mem_upto.1 c.2.1; scalar_tac) fun _ => ?_
  refine ite_spec (fun _ => acquits fun c => c.2.2.1 (congrArg _ ‹_›)) fun _ => ?_
  have i2 : x.dealer.val ≤ g.n := by scalar_tac
  have l2 : x.sender.val ≤ g.n := by scalar_tac
  have hi : x.dealer.val ∈ g.parties := mem_upto.2 ⟨by scalar_tac, i2⟩
  have hl : x.sender.val ∈ g.parties := mem_upto.2 ⟨by scalar_tac, l2⟩
  have il : x.dealer.val ≠ x.sender.val := fun e => ‹¬ x.dealer = x.sender› (UScalar.eq_of_val_eq e)
  apply spec_bind (fits_spec h x.shape)
  intro b hb
  refine ite_spec (fun _ => ?_) fun _ => acquits fun c => ‹¬ _› (hb.2 c.2.2.2.1)
  have hf := hb.1 ‹_›
  refine ite_spec (fun _ => acquits fun c => by have := c.2.2.2.2.1; scalar_tac) fun _ => ?_
  simp only [ea, bind_tc_ok]
  refine ite_spec (fun _ => ?_) fun _ => acquits fun c => by have := c.2.2.2.2.2.1; scalar_tac
  refine ite_spec (fun _ => ?_) fun _ => acquits fun c => by have := c.2.2.2.2.2.2.1; scalar_tac
  apply spec_bind (sig_len_spec h)
  intro n₁ h₁
  refine ite_spec (fun _ => ?_) fun _ => acquits fun c => by have := c.2.2.2.2.2.2.2.1; scalar_tac
  apply spec_bind (header_len_spec h)
  intro n₂ h₂
  refine ite_spec (fun _ => ?_) fun _ => acquits fun c => by have := c.2.2.2.2.2.2.2.2.1; scalar_tac
  apply spec_bind SEAL_LEN_spec
  intro n₃ h₃
  refine ite_spec (fun _ => ?_) fun _ => acquits fun c => by have := c.2.2.2.2.2.2.2.2.2.1; scalar_tac
  apply spec_bind (parcel_len_spec h _ hf _ _ i2 l2)
  intro n₄ h₄
  refine (spec_ok _).2 ⟨fun c => ⟨hi, hl, il, hf, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac,
    by scalar_tac, by scalar_tac⟩, fun c => ?_⟩
  have := c.2.2.2.2.2.2.2.2.2.2
  scalar_tac

theorem judges : Judges := fun O g X grp U x => by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have big := usize_big
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  unfold judge.Complaint.convicts Complaint.Convicts
  apply spec_bind (sized_spec U.group x)
  intro b hb
  split
  swap
  · exact acquits fun c => ‹¬ _› (hb.2 c.1)
  have hs := hb.1 ‹_›
  obtain ⟨hi, hl, -, hf, hτ, l₁, l₂, -, l₄, l₅, l₆⟩ := id hs
  simp only [complaintOf, bytes_length, terms] at hi hl hf hτ l₁ l₂ l₄ l₅ l₆
  obtain ⟨i1, i2⟩ := mem_upto.1 hi
  obtain ⟨l1, l2⟩ := mem_upto.1 hl
  obtain ⟨b1, b2, b3, -⟩ := shownLen_le U.group.ok hf x.dealer.val x.sender.val
  have b4 := (bodyAt_facts U.group.ok hf).1
  have cm := small_cast8 x.dealer (by omega)
  apply spec_bind (encode_spec x.shape)
  intro a1 ha1
  apply spec_bind (group_name_spec U.group)
  intro nm hnm
  apply spec_bind (group_rule_spec U.group)
  rintro ru ⟨hru, lru⟩
  simp only [lift, bind_tc_ok]
  apply spec_bind (Refine.Nilas.terms_encode_spec x.terms (by omega))
  rintro v ⟨hv, lv⟩
  apply spec_bind (label_session_spec U.runs _ _ _ _ _ U.wide (by rw [deref_val]; omega) (by rw [alen]; scalar_tac)
    (by rw [deref_val]; omega) (by rw [deref_val]; omega))
  intro sid hsid
  rw [to_slice_val, ha1, deref_val, deref_val, deref_val, hru, hv, hnm, ← sessionId] at hsid
  replace hsid : bytes sid.val = (complaintOf x).sid O g := hsid
  apply spec_bind (label_join_spec U.runs sid _ _ U.wide (by rw [deref_val]; omega))
  intro jd hjd
  apply spec_bind (list_key_spec U.group _ (by omega) (by omega))
  intro k hk
  apply spec_bind (verify_spec U.runs _ k _ _ _ (by rw [alen]; scalar_tac))
  intro b₁ hb₁
  rw [hk, join_label, to_slice_val, hjd, hsid, cm, deref_val, deref_val, U.group.set] at hb₁
  split
  swap
  · exact acquits fun c => ‹¬ _› (hb₁.trans c.2.1)
  have joined : (complaintOf x).Joined O g := hb₁.symm.trans ‹_›
  obtain ⟨j, ej, hj⟩ := less x.dealer (k := x.dealer.val - 1) (by omega)
  obtain ⟨a₁, e₁, h₁⟩ := times 64#usize 64 j (by omega)
  obtain ⟨a₂, e₂, h₂⟩ := times 64#usize 64 x.dealer (by omega)
  obtain ⟨a₃, e₃, h₃⟩ := times 64#usize 64 x.sender (by omega)
  simp only [ej, e₁, e₂, e₃, bind_tc_ok]
  apply spec_bind (vrange _ a₁ a₂ 64 (by omega) (by omega))
  rintro life ⟨hlife, -⟩
  apply spec_bind (sealed_spec U.runs U.wide sid _ life _ _ (by omega) (by rw [deref_val]; omega) (by rw [deref_val]; omega))
  intro b₂ hb₂
  rw [hsid, hlife, bytes_cut, h₁, hj, deref_val, deref_val] at hb₂
  split
  swap
  · exact acquits fun c => ‹¬ _› (hb₂.2 c.2.2.1)
  apply spec_bind (U.runs.kemKey x.seed)
  rintro ek ⟨hek, -⟩
  apply spec_bind (label_key_spec U.runs _)
  intro d hd
  apply spec_bind (label_leaf_spec U.runs _ _ (by rw [alen, deref_val]; scalar_tac))
  intro lf hlf
  apply spec_bind (uadd 64#usize a₃ (by scalar_tac))
  intro a₄ h₄
  apply spec_bind (uadd 128#usize a₃ (by scalar_tac))
  intro a₅ h₅
  apply spec_bind (vrange _ a₄ a₅ 64 (by scalar_tac) (by scalar_tac))
  rintro t ⟨ht, -⟩
  apply spec_bind (equal_spec U.runs t _)
  intro b₃ hb₃
  rw [ht, bytes_cut, to_slice_val, hlf, to_slice_val, hd, deref_val, deref_val, hek,
    show a₄.val = 128 + 64 * (x.sender.val - 1) by scalar_tac] at hb₃
  split
  swap
  · exact acquits fun c => ‹¬ _› (hb₃.2 c.2.2.2.1)
  apply spec_bind (secret_of_spec U.runs x.seed _ (by rw [deref_val]; omega))
  intro s hs'
  apply spec_bind (receive_spec U _ hf sid _ _ _ _ s i2 l2 (by rw [deref_val]; omega) (by rw [deref_val]; omega))
  intro r hr
  rw [hs', hsid, deref_val, deref_val] at hr
  refine spec_mono (core.result.Result.is_err_spec r) fun z hz => ?_
  rcases r with y | e
  · exact ⟨fun c => by simp [hz] at c, fun c => absurd (congrArg Except.toBool hr.1) c.2.2.2.2⟩
  · exact ⟨fun _ => ⟨hs, joined, hb₂.1 ‹_›, hb₃.1 ‹_›, fun c => by
      have := (congrArg Except.toBool hr).symm.trans c; simp [Except.toBool] at this⟩, fun _ => by simp [hz]⟩

theorem agrees : Agrees := fun O g x z cms hg hs hj e₁ e₂ e₃ e₄ e₅ e₆ lc hd => by
  obtain ⟨-, -, -, hf, -, -, -, -, l₁, l₂, l₃⟩ := id hs
  have p₁ : (x.header ++ x.sl ++ cms ++ x.parcel).take g.headerLen = x.header := by
    rw [List.append_assoc, List.append_assoc, List.take_left' l₁]
  have p₂ : cut (x.header ++ x.sl ++ cms ++ x.parcel) g.headerLen 7219 = x.sl := by
    rw [cut, List.append_assoc, List.append_assoc, List.drop_left' l₁, List.take_left' l₂]
  have p₃ : cut (x.header ++ x.sl ++ cms ++ x.parcel) (g.headerLen + 7219) (64 * x.shape.lots g) = cms := by
    rw [cut, List.append_assoc, List.drop_left' (by rw [List.length_append, l₁, l₂]), List.take_left' lc]
  have p₄ : (x.header ++ x.sl ++ cms ++ x.parcel).drop (g.headerLen + 7219 + 64 * x.shape.lots g) = x.parcel :=
    List.drop_left' (by rw [List.length_append, List.length_append, l₁, l₂, lc])
  have p₅ : cut (x.header ++ x.sl ++ cms ++ x.parcel) (g.headerLen + 7219 + 64 * x.shape.lots g) 1568 = x.parcel.take 1568 := by
    rw [cut, p₄]
  unfold Dealt.verdict Complaint.Convicts Complaint.Fails Authentic
  dsimp only
  rw [e₁, e₂, e₃, e₄, e₅, e₆, Nat.add_sub_cancel_left, p₁, p₂, p₃, p₄, p₅]
  split
  · rename_i c
    exact ⟨fun y => absurd ⟨hd, y.2.2.2.1, y.2.2.1⟩ c, nofun⟩
  rename_i c
  obtain ⟨-, c₂, c₃⟩ := not_not.1 c
  split <;> rename_i e
  · exact ⟨fun y => absurd (congrArg Except.toBool e) y.2.2.2.2, nofun⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨hs, hj, c₃, c₂, fun y => by rw [e] at y; simp [Except.toBool] at y⟩⟩

theorem lengths : AllNumbers := fun grp g h sh i l hs => by
  have hn := h.n
  have st : shape.Group.streams grp i l ⦃ b => b = true ↔ i.val ≤ g.n ∧ l.val ≤ g.n ∧ g.Streams i.val l.val ⦄ := by
    by_cases c : i.val ≤ g.n ∧ l.val ≤ g.n
    · exact spec_mono (streams_spec h i l c.1 c.2) fun b hb => hb.trans ⟨fun y => ⟨c.1, c.2, y⟩, fun y => y.2.2⟩
    · unfold shape.Group.streams
      split
      · exact acquits fun y => c ⟨y.1, y.2.1⟩
      rw [if_pos (by scalar_tac)]
      exact acquits fun y => c ⟨y.1, y.2.1⟩
  have pl : deal.parcel_len grp sh i l ⦃ n => n.val = if i.val ≤ g.n ∧ l.val ≤ g.n then parcelLen g (shapeOf sh) i.val l.val
      else 1568 + packedLen ((shapeOf sh).values g) ⦄ := by
    split
    · exact parcel_len_spec h sh hs i l (And.left ‹_›) (And.right ‹_›)
    rename_i c
    have hc := ct_val
    have big := usize_big
    obtain ⟨-, -, -, -, -, -, -, -, -, k, -⟩ := sizes h.ok hs
    unfold deal.parcel_len
    apply spec_bind st
    intro b hb
    rw [if_neg fun y => c ⟨(hb.1 y).1, (hb.1 y).2.1⟩]
    step as ⟨n, hn⟩
    have : n.val ≤ 1314 * 10240 + 8 := by rw [hn, Shape.values]; omega
    step as ⟨m, hm⟩
    have : m.val ≤ 2 ^ 30 := by rw [hm, packedLen]; omega
    step as ⟨r, hr⟩
    rw [hr, hc, hm, hn]
  refine ⟨st, pl, ?_⟩
  have big := usize_big
  obtain ⟨-, -, -, -, -, -, -, -, -, k, -⟩ := sizes h.ok hs
  obtain ⟨b1, -, b3, -⟩ := shownLen_le h.ok hs i.val l.val
  obtain ⟨p, ep, hp⟩ := spec_imp_exists pl
  have : p.val ≤ 2 ^ 30 := by
    rw [hp]
    split
    · omega
    · rw [packedLen, Shape.values]; omega
  unfold keygen.shown_len
  simp only [ep, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  step as ⟨r, hr⟩
  omega

end Refine.RangeKeys
