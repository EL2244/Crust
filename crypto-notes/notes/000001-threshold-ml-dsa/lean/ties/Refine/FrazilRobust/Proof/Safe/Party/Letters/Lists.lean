import Refine.FrazilRobust.Proof.Safe.Party.Letters.Base
import Refine.FrazilRobust.Proof.Safe.Party.Sheets
import Refine.FrazilRobust.Proof.Held.Open
/-! # Parts on lists return -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Letters
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open Common (Bytes)
open frazil_robust.ahead (Ahead)
open Refine.FrazilRobust.Proof.Fits (Thins Touch Light)
variable [X : Ext] {aes : Cipher} {M N : Memory} {u : ℕ}

/-- What the steps need of a memory, after u uses at most of the key for claims. -/
structure Well (aes : Cipher) (M : Memory) (u : ℕ) : Prop where
  fit : FitMemory M
  live : Live M.holder u
  busy : ∀ A ∈ M.work, Busy aes M.holder.share M.holder.keys A u
  marks : ∀ o ∈ M.lists, o.tale.d.length = 64
theorem Well.mono {u'} (h : Well aes M u) (e : u ≤ u') : Well aes M u' := ⟨h.fit, h.live.mono e, fun A m => (h.busy A m).mono e, h.marks⟩
/-- The batch in work stays or ends, and the memory takes no batch. -/
def Quiet (M N : Memory) : Prop := (N.work = none ∨ N.work = M.work) ∧ ∀ x ∈ N.shelf, ∃ y ∈ M.shelf, x.source = y.source
omit X in
theorem Quiet.refl (M : Memory) : Quiet M M := ⟨.inr rfl, fun x m => ⟨x, m, rfl⟩⟩
omit X in
theorem Quiet.trans {K} (a : Quiet M N) (b : Quiet N K) : Quiet M K :=
  ⟨b.1.elim .inl fun e => e ▸ a.1, fun x m => let ⟨y, p, q⟩ := b.2 x m; let ⟨z, r, s⟩ := a.2 y p; ⟨z, r, q.trans s⟩⟩
omit X in
theorem quiet_of (w : N.work = none ∨ N.work = M.work) (t : Thins M.shelf N.shelf) : Quiet M N := ⟨w, fun x m => let ⟨y, a, b⟩ := t.2 x m; ⟨y, a, b.2.1⟩⟩
omit X in
theorem Quiet.unclashed (q : Quiet M N) (h : M.Unclashed) : N.Unclashed := fun A a x m e => by
  obtain ⟨y, p, r⟩ := q.2 x m
  rcases q.1 with z | z <;> rw [z] at a
  exacts [(nomatch a), r.trans (h A a y p (r ▸ e))]
/-- The end of such a part. -/
def Soft (aes : Cipher) (M : Memory) (u : ℕ) (r : Except Abort Bytes) (N : Memory) : Prop := Well aes N (u + 512) ∧ Brief r ∧ Quiet M N
theorem Well.soft (h : Well aes N u) (q : Quiet M N) {r} (b : Brief r) : Soft aes M u r N := ⟨h.mono (Nat.le_add_right ..), b, q⟩
omit X in
theorem brief_error (e) : Brief (.error e) := fun _ c => by cases c
omit X in
theorem brief_ok {v : Bytes} (h : v.length < 2 ^ 50) : Brief (.ok v) := fun _ c => by cases c; exact h
omit X in
theorem brief_nil : Brief (.ok []) := brief_ok (by simp)
theorem Well.close (h : Well aes M u) (i keep) : Well aes (M.close i keep) u ∧ Quiet M (M.close i keep) := by
  obtain ⟨-, a, b⟩ := close_same M i keep
  have f := Fits.close_fit h.fit i keep
  rcases e : M.lists[i]? with _ | o
  · rw [Fits.close_none e]; exact ⟨h, .refl M⟩
  refine ⟨⟨f, b ▸ h.live, by rw [a, b]; exact h.busy, fun z m => ?_⟩, quiet_of (.inr a) (Fits.close_facts (Fits.fit_iff.1 h.fit).1 e keep).1⟩
  rw [Fits.close_eq e] at m
  exact (List.mem_or_eq_of_mem_set m).elim (h.marks z) fun q => q ▸ h.marks o (List.mem_of_getElem? e)
theorem Well.signed (h : Well aes M u) {t} (s : Signed M.holder u t) : Well aes { M with holder := t } (u + 512) := by
  have f := Fits.holder_fit h.fit t.signer M.holder.crew
  rw [← s.1] at f
  exact ⟨f, s.2, fun A m => by rw [s.1]; exact (h.busy A m).mono (Nat.le_add_right ..), h.marks⟩

/-! ## A list fits after each move -/
section
variable {h : holder.Holder} {o : Opened} (F : FitList h.share.group h.keys.me.val o) {x : Except Abort Bytes × Opened × holder.Holder}
include F
theorem fit_account {n} (e : o.account aes h n = .ok x) : FitList h.share.group h.keys.me.val x.2.1 := by
  obtain ⟨_, -, rfl⟩ | ⟨_, -, v⟩ := Lists.andThen_ok e
  · exact F
  obtain ⟨_, -, rfl⟩ := map_ok v
  exact Lists.fit_bodies F _ _ fun b m => ⟨rfl, rfl, (F.bodies.2 b (List.mem_of_getElem? m)).2.2⟩
theorem fit_sign {l r} (e : o.sign aes h l r = .ok x) : FitList h.share.group h.keys.me.val x.2.1 := by
  obtain ⟨_, -, rfl⟩ | ⟨_, -, v⟩ := Lists.andThen_ok e
  · exact F
  obtain ⟨_, -, rfl⟩ := map_ok v
  exact ⟨F.tale, F.seats, F.work, F.bodies, F.sent, F.quarrel⟩
theorem fit_lanes {n v} (e : Calling.andThen (tried (o.lanesOn h n v)) (o, h) (fun y => .ok (.ok y.1, y.2, h)) = .ok x) :
    FitList h.share.group h.keys.me.val x.2.1 := by
  obtain ⟨_, -, rfl⟩ | ⟨a, e', w⟩ := Lists.andThen_ok e
  · exact F
  cases ok_inj w
  clear e
  have e : o.lanesOn h n v = some (.ok a) := tried_ok e'
  simp only [Opened.lanesOn, Lists.tbind_ok, Frazil.Proof.Lists.pure_ok] at e
  obtain ⟨_, -, _, c, _, -, rfl⟩ := e
  refine Lists.fit_bodies F _ _ fun b m => ⟨rfl, rfl, ?_⟩
  have := (F.bodies.2 b (List.mem_of_getElem? m)).2.2
  have c := Frazil.Proof.Lists.try_inj.1 c
  rw [need] at c
  split at c
  · rename_i z; simp [show o.bodies[n]? = some b from m] at z; simp; omega
  · cases c
theorem fit_dispute (hj : h.keys.me.val < 32) (ho : o.held) (d : o.tale.d.length = 64) {b} (e : o.dispute aes h b = .ok x) :
    FitList h.share.group h.keys.me.val x.2.1 := by
  obtain ⟨_, -, rfl⟩ | ⟨c, e0, v⟩ := Lists.andThen_ok e
  · exact F
  obtain ⟨⟨_ | a, z⟩, -, w⟩ := ok_of_bind v
  · cases ok_inj w; exact F
  obtain ⟨_, -, rfl⟩ | ⟨_, -, w'⟩ := Lists.andThen_ok w
  · exact F
  cases ok_inj w'
  obtain ⟨_, -, ⟨⟩⟩ | ⟨_, s1, e1⟩ := bind_ok e0
  obtain ⟨_, -, ⟨⟩⟩ | ⟨_, s2, e2⟩ := bind_ok e1
  obtain ⟨_, -, ⟨⟩⟩ | ⟨_, -, e3⟩ := bind_ok e2
  obtain ⟨_, -, ⟨⟩⟩ | ⟨ψ, s4, e4⟩ := bind_ok e3
  obtain ⟨t1, -⟩ | ⟨-, ⟨⟩⟩ := test_ok s1
  obtain ⟨t2, -⟩ | ⟨-, ⟨⟩⟩ := test_ok s2
  obtain ⟨_, t4, ⟨⟩⟩ := rich_ok s4
  obtain ⟨_ | y, -, ⟨⟩⟩ := run_map_ok e4
  obtain ⟨l1, l2⟩ := Lists.sketches_length t4
  rw [Lists.others_length hj F] at l1 l2
  refine ⟨F.tale, F.seats, (absurd ho ·), F.bodies, F.sent, ?_⟩
  rintro _ ⟨⟩
  exact ⟨F.bodies.1 ▸ t2.1, d, by simp only [List.length_take, List.length_drop]; split at t1 <;> omega, l1, l2⟩
end

theorem starts_some (O : Outside aes) (h y μ coin positions born) : (starts aes h y μ coin positions born).isSome :=
  Served.map_some _ (by simpa [drawn, ExceptT.run] using padded_some O.2.2.1 h _ 0 0 _)
variable (O : Outside aes) (hu : u < 2 ^ 62) (W : Well aes M u)
include W
theorem onHeld_goes {i o f} (e : M.lists[i]? = some o) (mv : ∃ x, f M.holder o = .ok x ∧ Signed M.holder u x.2.2 ∧ Brief x.1) (l : Light M.holder o (f M.holder o))
    (fit : ∀ x, f M.holder o = .ok x → FitList M.holder.share.group M.holder.keys.me.val x.2.1) : Goes (onHeld i f) M (Soft aes M u) := by
  obtain ⟨x, q, s, b⟩ := mv
  have t := (l x q).1.1
  refine ⟨(x.1, { M with lists := M.lists.set i x.2.1, holder := x.2.2 }), by
    show M.lists[i]?.elim _ _ = _; rw [e]; show thenMap _ _ = _; rw [q]; exact bind_tc_ok .., ?_, b, .inr rfl, (Quiet.refl M).2⟩
  exact Well.signed (M := { M with lists := M.lists.set i x.2.1 }) ⟨Fits.set_fit W.fit e (fit x q) (by rw [t]), W.live, W.busy, fun z m =>
    (List.mem_or_eq_of_mem_set m).elim (W.marks z) fun c => by rw [c, t]; exact W.marks o (List.mem_of_getElem? e)⟩ s
theorem Well.list {i : ℕ} {o} (e : M.lists[i]? = some o) : FitList M.holder.share.group M.holder.keys.me.val o := (W.fit.lists.2 o (List.mem_of_getElem? e)).1
omit W X in
theorem showing_goes {i o b} (e : M.lists[i]? = some o) : Goes (showing i b) M fun r N =>
    (∃ keep, N = M.close i keep) ∧ ∀ n, r = .ok n → n < o.bodies.length := by
  refine (both (P := fun r _ => ∀ n, r = .ok n → n = byteIn b 0) (.get (.becomes (.inside .test (fun _ _ => .pure fun _ c => by cases c; rfl) fun _ _ c => nomatch c)))
    (Fits.showing_ends e)).mono fun r N ⟨p, q⟩ => ?_
  cases r
  · exact ⟨⟨_, q⟩, fun _ c => nomatch c⟩
  · obtain ⟨⟨_, a, -⟩, q⟩ := q
    exact ⟨⟨_, q⟩, fun n c => p n c ▸ (List.getElem?_eq_some_iff.1 a).1⟩
include O hu
theorem onList_goes {i o} (kind b) (e : M.lists[i]? = some o) : Goes (onList aes i kind b) M (Soft aes M u) := by
  have F := W.list e
  have cl (keep) := W.close i keep
  have shut (keep) : (M.close i keep).lists[i]? = some o.shut := (Fits.close_at e keep).1
  have held {keep f} (h : Goes (onHeld i f) (M.close i keep) (Soft aes (M.close i keep) u)) : Goes (onHeld i f) (M.close i keep) (Soft aes M u) :=
    h.mono fun _ _ q => ⟨q.1, q.2.1, (cl keep).2.trans q.2.2⟩
  unfold onList
  refine .get (.inside (P := (· = o)) (.rich (by rw [e]; rfl) fun a q => Option.some.inj (q.symm.trans e)) ?_ fun _ => W.soft (.refl M) (brief_error _))
  intro o' eo
  rw [eo]
  refine Work.ite (fun c => .inside (P := fun y => o.step aes M.holder M.shelf (byteIn b 0) b.tail = some y)
    (.rich (step_some O W.live hu F ..) fun _ q => q) (fun y q => ?_) fun _ => W.soft (.refl M) (brief_error _)) fun _ => Work.ite (fun _ => .map ?_) fun _ =>
    Work.ite (fun _ => ?_) fun _ => Work.ite (fun _ => .map ?_) fun _ => Work.ite (fun _ => ?_) fun _ => .becomes (Work.ite (fun c => ?_) fun _ => .map ?_)
  · cases y with
    | error _ => exact .becomes (.throw ((cl none).1.soft (cl none).2 (brief_error _)))
    | ok y =>
      obtain ⟨-, -, -, -, -, k3, -⟩ := Lists.keeps aes _ _ o _ _ y F c.2.2 q
      have sub : ((o.positions.drop o.picks.length).take (byteIn b 0)).Sublist o.positions := (List.take_sublist ..).trans (List.drop_sublist ..)
      refine .becomes (.pure (Well.soft ⟨Fits.step_fit W.fit e c.2.2 q, W.live, W.busy, fun z m => (List.mem_or_eq_of_mem_set m).elim (W.marks z) fun d => ?_⟩
        (quiet_of (M := M) (.inr rfl) (by rw [k3]; exact (Fits.marked_facts _ (fun x hx => (W.fit.lists.2 o (List.mem_of_getElem? e)).2.2.1 x (sub.subset hx)) M.shelf).1))
        (brief_ok ((Lists.step_fit W.fit.holder.1 F c.2.2 q).2.trans (by norm_num)))))
      obtain ⟨told, a, v, s, -, -, -, -, e2⟩ := Lists.step_shape q
      obtain ⟨_, _, _, e3, -⟩ := Lists.message_shape e2
      rw [d, e3]
      simp [Lists.noted, Tale.d, stepDigest, digest]
  · refine (showing_goes e).mono ?_
    rintro (_ | _) _ ⟨⟨k, rfl⟩, -⟩
    exacts [(cl k).1.soft (cl k).2 (brief_error _), (cl k).1.soft (cl k).2 brief_nil]
  · refine (showing_goes e).bind ?_ (by rintro _ _ ⟨⟨k, rfl⟩, -⟩; exact (cl k).1.soft (cl k).2 (brief_error _))
    rintro n _ ⟨⟨k, rfl⟩, -⟩
    have G := (cl k).1.list (shut k)
    refine held (onHeld_goes (cl k).1 (shut k) ?_ (Fits.light_lanes rfl _ _) fun _ => fit_lanes G)
    obtain ⟨y, q, br⟩ := lanesOn_some O (cl k).1.live hu G n (b.drop 33)
    exact then_moves (Q := fun x : Except Abort Bytes × Opened × holder.Holder => Signed _ u x.2.2 ∧ Brief x.1) (P := fun a => Brief (.ok a.1))
      (.tried (q ▸ rfl) fun a z => by cases q.symm.trans z; exact br) (fun _ => ⟨Sheets.signed_same (cl k).1.live, brief_error _⟩)
      fun _ p => ⟨_, rfl, Sheets.signed_same (cl k).1.live, p⟩
  · refine (showing_goes e).mono ?_
    rintro (_ | n) _ ⟨⟨k, rfl⟩, p⟩
    · exact (cl k).1.soft (cl k).2 (brief_error _)
    · refine (cl k).1.soft (cl k).2 (brief_ok ?_)
      dsimp only
      rw [getElem!_pos o.bodies n (p n rfl), pack, le_length, (F.bodies.2 _ (List.getElem_mem _)).2.1.1]; norm_num
  · exact onHeld_goes W e (sign_moves O W.live hu F _ _) (Fits.light_sign _ _ _ _) fun _ => fit_sign F
  · rw [if_neg (by omega)]
    have G := (cl none).1.list (shut none)
    exact held (onHeld_goes (cl none).1 (shut none) (dispute_moves O (cl none).1.live hu G b) (Fits.light_dispute _ rfl _) fun _ =>
      fit_dispute G (me_lt (cl none).1.live) rfl (W.marks o (List.mem_of_getElem? e)))
  · have z (r) (br : Brief r) : Soft aes M u r (if kind = 12 then { M.close i none with lists := (M.close i none).lists.eraseIdx i } else M.close i none) := by
      split
      · have w := (cl none).1
        exact Well.soft ⟨Fits.erase_fit w.fit i, w.live, w.busy, fun y m => w.marks y (List.mem_of_mem_eraseIdx m)⟩ (cl none).2 br
      · exact (cl none).1.soft (cl none).2 br
    exact .ends .test (fun _ _ => z _ brief_nil) fun _ => z _ (brief_error _)
theorem listing_goes (b) : Goes (listing aes b) M (Soft aes M u) := by
  have bg : Goes (begins aes b) M fun r N => ∀ v : Bytes, r = .ok v → v.length < 2 ^ 50 ∧ ∃ o : Opened, N.lists = M.lists ++ [o] ∧ o.tale.first.length = 64 := by
    have no (e : Abort) : ∀ v : Bytes, Except.error e = .ok v → v.length < 2 ^ 50 ∧ ∃ o : Opened, M.lists = M.lists ++ [o] ∧ o.tale.first.length = 64 :=
      fun _ c => nomatch c
    have pl {α : Type} (x : Except Abort α) : Ends (plainly x) fun _ => True := .plainly fun _ _ => trivial
    refine .get (.inside .test (fun _ _ => .inside (pl _) (fun A _ => .inside (pl _) (fun names _ => .inside (pl _) (fun i _ => .inside .test (fun _ _ =>
      .inside (.rich (starts_some O ..) fun _ q => q) (fun x q => .becomes (.pure ?_)) no) no) no) no) no) no)
    rintro _ ⟨⟩
    have t := (Fits.starts_facts q).1
    simp only [Prod.mk.injEq] at t
    refine ⟨?_, _, rfl, by rw [t.2.2.2.2.1]; simp [listDigest, digest]⟩
    obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨l1, l2⟩ := Lists.padded_length ez (by simp [OverP])
    have a := Served.flat_le (f := kBytes) (k := 32) (l := z.k) fun _ _ => (le_length ..).le
    simp only [Opened.show', Both.bytes, List.length_eq_zero_iff.1 l2, List.flatMap_nil, List.append_nil]
    rw [l1] at a
    exact a.trans_lt (by simp)
  refine (both bg (Fits.begins_ends b M)).catch' ?_ fun e t q => .modify (.throw ?_)
  · rintro v N ⟨p, q⟩
    obtain ⟨len, o, a, d⟩ := p v rfl
    have f := Fits.Began.loose q (Fits.fit_iff.1 W.fit).1
    have f := Fits.fit_iff.2 ⟨f.1, f.2 (Fits.fit_iff.1 W.fit).2⟩
    obtain ⟨A, i, o', -, -, -, s, c, fl, bt, -, -, -, free, -, rfl⟩ := q
    simp only [Prod.mk.injEq] at s
    obtain rfl : o' = o := by simpa using a
    exact Well.soft ⟨f, W.live, W.busy, List.forall_mem_append.2 ⟨W.marks, by simpa [Tale.d, s.2.2.2.2] using d⟩⟩
      (quiet_of (M := M) (.inr rfl) (Fits.listedOn_facts (Fits.fit_iff.1 W.fit).1.nodup bt c fl free).1) (brief_ok len)
  · cases (q.2 : t = M)
    cases (Memory.coinIn b).bind M.find
    exacts [W.soft (.refl M) (brief_error _), (W.close ..).1.soft (W.close ..).2 (brief_error _)]

end Refine.FrazilRobust.Proof.Letters
