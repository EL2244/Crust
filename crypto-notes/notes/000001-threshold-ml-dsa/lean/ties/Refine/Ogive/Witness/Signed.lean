import Refine.Ogive.Statement.Signed
import Refine.Ogive.Witness.Runs
import Refine.Ogive.Witness.Call
import Refine.Ogive.Witness.Signed.Desk
import Refine.Ogive.Witness.Signed.Real
/-! # The translated calls reach a signature -/
noncomputable section
namespace Refine.Ogive.Witness.Call
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ogive
open Common hiding fixed part Vec
open Aeneas.Std.alloc.vec (Vec)
open Whole (vecOf toVecs_same toVec_same same_eq runs_ok moves_ok moved_ok half_val)
set_option maxRecDepth 100000

/-- Four replies as a value of the code, and the first of them. -/
theorem four {a b c d : Bytes} (h : Brief a ∧ Brief b ∧ Brief c ∧ Brief d) : ∃ v : Vec (Vec U8), owned v.deref.val = [a, b, c, d] ∧
    ∀ u, Same u a → v.val[0]! = u := by
  have k := toVecs_same (l := [a, b, c, d]) (by simp) (by simpa using h)
  refine ⟨_, k.lent, fun u hu => same_eq ?_ hu⟩
  rw [Whole.vecOf_val (by simp)]; exact toVec_same h.1
theorem signed (recovers : Recovers) (makes : Makes) (keeps : Keeps) (coordinates : Coordinates) : Signed := by
  obtain ⟨rho, B, t, ctx, msg, x, pk, z, σ, l1, ex, lc, lm, lx, hx, hz, real⟩ := signs_pairs
  have key : Keyed pairs rho B := ⟨pairs_tame, rfl, l1, ex⟩
  let _ := outside
  obtain ⟨-, KC⟩ := recovers toy computes
  obtain ⟨R, T, MC⟩ := makes toy computes
  obtain ⟨K, BC, LC, -, CC⟩ := keeps toy computes
  obtain ⟨RD, RB, RS, DC, SC⟩ := coordinates toy computes
  obtain ⟨s, e0, g0, i0, p0⟩ := recover_toy (t := t) key (i := 1) (by simp [Terms.parties, pairs]) serves.2.2
  have hs : First s := ⟨by rw [g0]; rfl, by rw [g0]; rfl, i0, p0⟩
  obtain ⟨hpk, made, good⟩ := real s.g (by rw [hs.τ]; decide) (by rw [hs.τ]; rfl) (by rw [g0]; rfl) (by rw [g0]; rfl)
    (by rw [g0]; simp [Group.t, grp])
  rw [hs.τ] at hpk
  obtain ⟨s1, s2⟩ := data_short (t := t) key
  have hd := toVec_same (b := described pairs) s1
  have hdt := toVec_same (b := data pairs rho t) s2
  have hc := toVec_same (b := ctx) (by rw [Brief]; omega)
  have hm := toVec_same (b := msg) (by rw [Brief]; omega)
  generalize Whole.toVec (described pairs) = d at hd
  generalize Whole.toVec (data pairs rho t) = dt at hdt
  generalize Whole.toVec ctx = cv at hc
  generalize Whole.toVec msg = mv at hm
  -- The key, and the pool
  obtain ⟨sd, hsd⟩ := array_of 32#usize (seed 1) rfl
  obtain ⟨fr, hfr⟩ := array_of 96#usize fresh rfl
  obtain ⟨a, c0, ha⟩ := runs_ok (KC.recover sd d.deref dt.deref) (by rw [hsd, hd.lent, hdt.lent, e0])
  obtain ⟨box, ec, -⟩ := check_toy (t := t) key
  obtain ⟨g, d0, hg⟩ := runs_ok (KC.group d.deref dt.deref) (y := s.g) (by rw [hd.lent, hdt.lent, ec, g0]; rfl)
  obtain ⟨y₀, y₁, eb, er, t₁, es⟩ := relay_pairs hs
  obtain ⟨⟨u₀, q0⟩, d1, hu₀, h0⟩ := runs_ok (MC.begin g _ (Whole.half 15) (Whole.half 16) (Whole.half 0) hg) (by
    rw [half_val (by decide), half_val (by decide), half_val (by decide)]; exact eb)
  obtain ⟨m, b0, G, e1, m1, m2, hG, e2⟩ := pool_toy hs
  have b0e : b0 = fresh.take 48 := by
    unfold Signer.toss at e1
    simp only [hs.τ, show ¬ pairs.form = .three by decide, if_false, Bind.bind, Except.bind, pure, Except.pure] at e1
    repeat' split at e1
    all_goals cases e1
    rfl
  subst b0e
  obtain ⟨⟨u, r0⟩, c1, hu, k0⟩ := runs_ok (MC.toss a s q0.deref fr ha) (by rw [hfr, Same.lent h0, e1])
  obtain ⟨v0, w0, z0⟩ := four (a := fresh.take 48) (b := fresh.take 48) (c := fresh.take 48) (d := fresh.take 48) (by simp [Brief])
  obtain ⟨⟨r, u₁⟩, d2, hr, -⟩ := spec_imp_exists (MC.round u₀ y₀ v0.deref hu₀)
  obtain ⟨q₁, rfl, h1, hu₁⟩ := Whole.gave_ok hr (y := (y₁, _)) (by rw [w0]; exact er)
  obtain ⟨zz, d3, hzz⟩ := runs_ok (MC.seen u₁ y₁ hu₁) es
  obtain ⟨made', c2, hp⟩ := runs_ok (MC.step u m a s q₁.val[0]!.deref hu ha (fun _ => hs.τ.trans m1.symm)
    (fun r hr => by rw [m2] at hr; cases hr)) (by rw [(h1.place (by decide)).lent, e2])
  rcases made' with _ | p
  · exact hp.elim
  replace hp : IsPool m.τ p (pool G 0 none) := hp
  obtain ⟨k₀, c3, hk₀⟩ := spec_imp_exists (BC.new a s ha)
  obtain ⟨⟨⟩, k₁, c4, -, hk₁⟩ := moves_ok (BC.keep k₀ _ _ p _ hk₀ hp fun _ => m1.trans hs.τ.symm) (keep_toy hs)
  obtain ⟨c₀, d4, hc₀⟩ := runs_ok (DC.new g _ (Whole.half 15) hg) (y := ⟨s.g, 15, [], [], []⟩) (by
    rw [half_val (by decide), Coordinator.new, need_pos (by rw [hs.τ]; exact serves.1)]; rfl)
  obtain ⟨id, c₁, d5, hid, hc₁⟩ := moved_ok (DC.keep c₀ _ _ zz _ hc₀ hzz (fun _ => t₁.trans hs.τ.symm)) (desk_keep hs)
  -- The block
  obtain ⟨⟨s₁, q2⟩, c₂, d6, ⟨hs₁, h2⟩, hc₂⟩ := moved_ok (DC.commit c₁ _ id 1#usize hc₁) (by rw [hid]; exact desk_commit hs)
  obtain ⟨y, b1, e4⟩ := commit_toy hs hG [ones 16]
  obtain ⟨va, la, hva, e4'⟩ := commit_reply hs hG [ones 16]
  obtain rfl : b1 = ones 64 ++ pack 10 va ++ zeros 32 := by rw [e4] at e4'; exact Except.ok.inj e4'
  obtain ⟨r1, k₂, c5, k1, hk₂⟩ := moves_ok (BC.commit k₁ _ q2.deref hk₁) (by rw [Same.lent h2, e4])
  obtain ⟨lv, hv, -⟩ := veiled_facts ⟨lx, hx⟩
  obtain ⟨l₂, n₂, f₂⟩ := fill (t := (veiled x).take 768) la (by simp [lv]) hva fun y hy => hv y (List.mem_of_mem_take hy)
  have n₁ : ∀ y ∈ List.replicate 768 0, y < 1024 := fun y hy => by rw [List.eq_of_mem_replicate hy]; decide
  have l₁ : (List.replicate 768 0).length = 768 := List.length_replicate ..
  obtain ⟨l₃, n₃, f₃⟩ := fill (t := (veiled x).drop 768) l₁ (by simp [lv]) n₁ fun y hy => hv y (List.mem_of_mem_drop hy)
  have eo := committed_desk hs ⟨la, l₁, l₂, l₃⟩ ⟨hva, n₁, n₂, n₃⟩ ⟨f₂, f₃⟩
  have brief {v : List ℕ} (hv : v.length = 768) : Brief (ones 64 ++ pack 10 v ++ zeros 32) := by simp [Brief, pack_length, hv]
  obtain ⟨v1, w1, z1⟩ := four ⟨brief la, brief l₁, brief l₂, brief l₃⟩
  obtain ⟨⟨s₂, q₃⟩, d7, hs₂, h3⟩ := runs_ok (DC.committed c₂ _ s₁ _ v1.deref hc₂ hs₁ fun _ => (congrArg Terms.form hs.τ).symm)
    (by rw [w1]; exact eo)
  obtain ⟨b2, e5⟩ := open_toy (G := G) hs [⟨y, ⟨0, 0, 0⟩, fun _ _ => 0⟩] [ones 16] ⟨lx, hx⟩
  obtain rfl := open_reply hs _ _ e5 ⟨by
    rw [List.append_assoc, List.append_assoc, readHead, num, num, part_head _ _ (by decide), part_head _ _ (by decide),
      List.take_append_of_le_length (by decide)]; decide, by simp [show head.length = 19 by decide]⟩
  obtain ⟨r2, k₃, c6, k2, hk₃⟩ := moves_ok (BC.open k₂ _ q₃.val[0]!.deref hk₂) (by rw [(Sames.place h3 (by decide)).lent, e5])
  obtain ⟨v2, w2, z2⟩ := four (a := zeros 48 ++ ones 48) (b := zeros 48 ++ ones 48) (c := zeros 48 ++ ones 48) (d := zeros 48 ++ ones 48)
    (by simp [Brief])
  obtain ⟨q4, c₃, d8, h4, hc₃⟩ := moved_ok (DC.opened c₂ _ s₂ _ v2.deref hc₂ hs₂ (fun _ => (congrArg Terms.form hs.τ).symm)
    (show 0 < cap by decide)) (by rw [w2]; exact opened_pairs hs ⟨lx, hx⟩)
  obtain ⟨⟨⟩, k₄, c7, -, hk₄⟩ := moves_ok (BC.take k₃ _ q4.deref hk₃) (by rw [h4.lent]; exact take_toy hs _ _ _ ⟨lx, hx⟩)
  -- The list
  obtain ⟨⟨t₀, q5⟩, c₄, d9, ⟨ht₀, h5⟩, hc₄⟩ := moved_ok (SC.list c₃ _ id (Whole.half 7) ⟨1#usize, 1#usize, 1#usize, 0#usize⟩ cv.deref mv.deref hc₃ (by
    rw [Slice.length, ← bytes_length, hm.lent]; exact lm.le.trans (by decide))) (by
      rw [hid, hc.lent, hm.lent]; exact list_pairs hs _ lc msg)
  obtain ⟨b3, e7⟩ := list_toy (G := G) hs (ones 64) (pairs.row.opened x) [⟨y, ⟨0, 0, 0⟩, fun _ _ => 0⟩] [ones 16] lc msg
  obtain rfl := list_reply hs hG _ _ e7 fun x hx => by
    rw [request, Sess.readList_request _ _ _ _ _ _ _ (by simp) (by decide) (by decide) (by decide) (by simp) (by simp) (by omega)] at hx
    cases hx; rfl
  have lq : (request ctx msg).length ≤ 2 ^ 30 := by simp [request, listRequest, poolNames]; omega
  obtain ⟨r3, k₅, c8, k3, hk₅⟩ := moves_ok (LC.approve k₄ _ q5.deref a.g.did a.g.gid a.i p.set cv.deref mv.deref hk₄
    (by rw [Slice.length, ← bytes_length, Same.lent h5]; exact lq))
    (by rw [Same.lent h5, hc.lent, hm.lent, ha.group.names.1, ha.group.names.2.1, ha.party.1, hs.gid, hp.set.2.1]; exact e7)
  obtain ⟨v3, w3, z3⟩ := four (a := ones 64) (b := ones 64) (c := ones 64) (d := ones 64) (by simp [Brief])
  obtain ⟨n1, c₅, d10, hn1, hc₅⟩ := moved_ok (SC.step _ t₀ _ c₄ _ v3.deref ht₀ hc₄ (fun _ => rfl) (Nat.zero_le _))
    (by rw [w3]; exact listed_pairs hs hpk)
  rcases n1 with ⟨t₁', q₆⟩ | _ | _ | _ <;> try exact hn1.elim
  obtain ⟨ch, far, dd, b4, e8⟩ := flags_toy hs hG (ones 64) _ y ⟨0, 0, 0⟩ [ones 16] hpk
  obtain rfl : b4 = ones 64 ++ zeros 33 := by
    have := flags_reply hs hG (ones 64) _ y ⟨0, 0, 0⟩ [ones 16] hpk
    rw [e8] at this; exact Except.ok.inj this
  obtain ⟨r4, k₆, c9, k4, hk₆⟩ := moves_ok (CC.flags k₅ _ q₆.val[0]!.deref hk₅) (by rw [(Sames.place hn1.2 (by decide)).lent, e8])
  obtain ⟨v4, w4, z4⟩ := four (a := ones 64 ++ zeros 33) (b := ones 64 ++ zeros 33) (c := ones 64 ++ zeros 33) (d := ones 64 ++ zeros 33)
    (by simp [Brief])
  obtain ⟨n2, c₆, d11, hn2, hc₆⟩ := moved_ok (SC.step _ t₁' _ c₅ _ v4.deref hn1.1 hc₅ (fun _ => rfl) (Nat.zero_le _))
    (by rw [w4]; exact flagged_pairs hs)
  rcases n2 with _ | ⟨t₂, q₇⟩ | _ | _ <;> try exact hn2.elim
  obtain ⟨K', b5, e9, lr⟩ := call_toy (s := s) (G := G) (some (ones 32)) (muOf s.g.tr ctx msg)
    ⟨ones 16, 15, 0, ones 64, pairs.row.opened x, [⟨y, ⟨0, 0, 0⟩, fun _ _ => 0⟩]⟩ (zeros 64) dd (.new (ones 64)) ch far pk [ones 16]
  obtain ⟨vp, lp, hvp, rfl⟩ := call_reply e9 lr
  obtain ⟨r5, k₇, c10, k5, -⟩ := moves_ok (CC.call k₆ _ q₇.val[0]!.deref hk₆) (by rw [(Sames.place hn2.2 (by decide)).lent, e9])
  obtain ⟨b, c, e, lb, lc', le, kk, en⟩ := answered_pairs (mu := muOf s.g.tr ctx msg) (w := pairs.row.opened x) hs hz made good lp hvp
  obtain ⟨v5, w5, z5⟩ := four (a := pack 20 vp) (b := b) (c := c) (d := e) (by simp [Brief, lr, lb, lc', le])
  obtain ⟨n3, c₇, d12, hn3, -⟩ := moved_ok (SC.step _ t₂ _ c₆ _ v5.deref hn2.1 hc₆ (fun _ => rfl) (Nat.zero_le _)) (by rw [w5]; exact en)
  rcases n3 with _ | _ | ⟨sig, last⟩ | _ <;> try exact hn3.elim
  obtain ⟨sig, rfl, hsig⟩ := Option.map_eq_some_iff.1 hn3.1
  refine ⟨outside, toy, computes, d, dt, cv, mv, sig, fun k => [q0, q₁.val[0]!, q2, q₃.val[0]!, q4, q5, q₆.val[0]!, q₇.val[0]!][k]!,
    fun k => [v0, v1, v2, v3, v4, v5][k]!, ⟨g, _, _, _, u₀, u₁, zz, c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, id, s₁, s₂, _, _, t₀, t₁', t₂, q₁, q₃, q₆,
      q₇, last, d0, form_inj.1 ?_, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, rfl, rfl, rfl, rfl, ?_⟩,
    sd, a, fr, u, p, k₀, k₁, k₂, k₃, k₄, k₅, k₆, k₇, c0, ha.party.1.trans i0, ?_, c2, c3, c4, ?_, ?_, c7, ?_, ?_, ?_⟩
  · rw [hg.terms.form, hs.τ]; rfl
  · rw [show bytes g.pk.val = s.g.pk from hg.names.2.2.2.1, hsig, show bytes mv.val = msg from hm, show bytes cv.val = ctx from hc]; exact good
  · exact z0 _ k0 ▸ c1
  · exact z1 _ k1 ▸ c5
  · exact z2 _ k2 ▸ c6
  · exact z3 _ k3 ▸ c8
  · exact z4 _ k4 ▸ c9
  · exact z5 _ k5 ▸ c10
end Refine.Ogive.Witness.Call
