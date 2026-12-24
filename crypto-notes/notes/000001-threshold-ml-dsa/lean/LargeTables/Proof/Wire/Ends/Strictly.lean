import LargeTables.Proof.Wire.Ends.StrictlyFresh
import LargeTables.Proof.Wire.Ends.StrictlyStep
import LargeTables.Proof.Wire.Ends.Wp

/-! # On strict replies each post is fresh -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Shares Plus)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed Valid)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key} {s s' : State R} {B : Rec R}

theorem Tight.quiet (t : Tight C key s B) (i : Inv g C C' key s B) (i' : Inv g C C' key s' B) (l : Loc C (Dead B) s'.desk.book) : Tight C key s' B :=
  (t.firm i.2).tight i'.2 l
theorem who_sent {j l J ch} (m) : B.who m ⊆ (B.sent C j l J ch).who m := by
  have : (B.sent C j l J ch).who = update B.who l (insert j (B.who l)) := by cases l <;> rfl
  rw [this]
  by_cases e : m = l
  · subst e; rw [update_self]; exact subset_insert ..
  · rw [update_of_ne e]
theorem who_self {j l J ch} : (B.sent C j l J ch).who l = insert j (B.who l) := by cases l <;> simp [Rec.sent]
theorem dead_sent {j l J ch u k} (h : Dead B u k) : Dead (B.sent C j l J ch) u k := h.imp fun _ a => ⟨a.1, by
  cases l with
  | release v => exact .inl a.2
  | _ => exact a.2⟩

section Send
variable (F : Fine (R := R) C C') (t : Tight C key s B) (i : Inv g C C' key s B) {j l J ch} (al : B.Allows C (.send j l J ch))
  (i' : Inv g C C' key s' (B.sent C j l J ch)) (loc : Loc C (Dead B) s'.desk.book)
include F t i i' loc
theorem before : Before C s'.desk.book B (s.listJob key) :=
  ⟨F.ok, F.card ▸ card_le_card F.sub, t.firm i.2, loc, fun q u e => (i'.2.numbers q u).1 (who_sent _ e), fun q u e => (i'.2.releases q u).1 (who_sent _ e),
    fun _ _ e => job_release i.2 e⟩
include al
/-- **A message is fresh,** and it keeps the strict facts. -/
theorem send_ok (hJ : ∀ v, l = .release v → J = s.listJob key v.list) : B.Fresh C (.send j l J ch) ∧ Tight C key s' (B.sent C j l J ch) := by
  have b := before F t i i' loc
  have loc' := loc.mono (D' := Dead (B.sent C j l J ch)) fun _ _ => dead_sent
  have me : j ∈ (B.sent C j l J ch).who l := who_self (C := C) ▸ mem_insert_self ..
  have rest {S : Finset p.Party} (a : B.Last C l S j) {q} (e : q ∈ S \ C) : q ∈ (B.sent C j l J ch).who l := by
    by_cases x : q = j
    exacts [x ▸ me, who_sent _ (a (mem_erase.2 ⟨x, e⟩))]
  cases l with
  | commit a => exact ⟨trivial, ((t.firm i.2).commit ..).tight i'.2 loc'⟩
  | list l => exact ⟨trivial, ((t.firm i.2).list ..).tight i'.2 loc'⟩
  | number v =>
    obtain ⟨c, f⟩ := (i'.2.numbers j v).1 me
    obtain ⟨hj, -, va, -⟩ := loc.called j v c
    have nd := not_done (l := .number v) hj al.1 al.2.1
    refine ⟨fun a => ?_, ((t.firm i.2).number al hj fun u e d => al.2.1 ?_).tight i'.2 loc'⟩
    · have all : All C s'.desk.book v := ⟨fun q e => ((i'.2.numbers q v).1 (rest a e)).1, va⟩
      split_ifs
      exacts [b.covers all f nd, b.blind_first all f nd]
    · subst e
      obtain ⟨x, y⟩ := (i.2.releases j u).1 (d.1 (mem_sdiff.2 ⟨hj, al.1⟩))
      obtain ⟨τ, z⟩ := Option.ne_none_iff_exists'.1 ((i.1.loc.form j u x).2.2 y).1
      have := (i.1.loc.called j u x).2.2.2.2.2.2 τ z
      exact (i.2.numbers j _).2 ⟨by rw [numbered, z]; exact this, f⟩
  | release v =>
    obtain ⟨c, f⟩ := (i'.2.releases j v).1 me
    obtain ⟨hj, -, va, -⟩ := loc.called j v c
    refine ⟨fun k a => ?_, ((t.firm i.2).release al hj).tight i'.2 loc'⟩
    exact b.blind_live ⟨fun q e => ((i'.2.releases q v).1 (rest a.2.1 e)).1, va⟩ a.1 (hJ v rfl ▸ a.2.2) (not_done (l := .release v) hj al.1 al.2.1)
end Send

/-- One message as the last act of a move. -/
theorem send_step (F : Fine (R := R) C C') (t : Tight C key s B) (i : Inv g C C' key s B) {j l J ch} {α : Type} {f : l.Msg R × l.Shut R → α}
    (a : Always C ((fun u => (f u, s')) <$> post (.send j l J ch)) B fun r B' => Inv g C C' key r.2 B') (loc : Loc C (Dead B) s'.desk.book)
    (hJ : ∀ v, l = .release v → J = s.listJob key v.list) :
    Strictly C ((fun u => (f u, s')) <$> post (.send j l J ch)) B fun r B' => Inv g C C' key r.2 B' ∧ Tight C key r.2 B' := by
  replace a := Wp.post_iff.1 (Wp.map_iff.1 a)
  refine Wp.map_iff.2 (Wp.post_iff.2 ?_)
  have ok := send_ok F t i a.1 (a.2 0 trivial) loc hJ
  exact ⟨⟨a.1, ok.1⟩, fun r _ => ⟨a.2 r trivial, ok.2⟩⟩

theorem move_step (F : Fine (R := R) C C') (t : Tight C key s B) (i : Inv g C C' key s B) (x : Move R)
    (a : Always C (outerMove g C C' Q ν key x s) B fun r B' => Inv g C C' key r.2 B') :
    Strictly C (outerMove g C C' Q ν key x s) B fun r B' => Inv g C C' key r.2 B' ∧ Tight C key r.2 B' := by
  have st {x : Call p} (hx : ∀ j n i, x ≠ .reclaim j n i) (i' : Inv g C C' key (s.onBook (still C Q s.desk.book x)) B) :
      Inv g C C' key (s.onBook (still C Q s.desk.book x)) B ∧ Tight C key (s.onBook (still C Q s.desk.book x)) B := ⟨i', t.quiet i i' (t.loc.still hx)⟩
  cases x with
  | hash z =>
    simp only [outerMove, Wp.map_iff, Wp.post_iff] at a ⊢
    exact ⟨⟨a.1, trivial⟩, fun _ _ => ⟨i, t⟩⟩
  | commit j b =>
    simp only [outerMove, Wp.ite_iff] at a ⊢
    refine ⟨fun w => ?_, fun _ => ⟨i, t⟩⟩
    have loc : Loc C (Dead B) (s.desk.commits j b).book := by
      unfold Desk.commits; dsimp only; split_ifs
      exacts [t.loc, t.loc.grow rfl rfl rfl (fun _ e => e) (Set.subset_insert ..)]
    have a := a.1 w
    simp only [Wp.ite_iff, Wp.bind_iff, Wp.pure_iff] at a ⊢
    refine ⟨fun e => send_step F t i (a.1 e) loc nofun, fun e => ?_⟩
    have a := a.2 e
    replace a := Wp.sample_iff.1 (Wp.map_iff.1 a)
    refine Wp.map_iff.2 (Wp.sample_iff.2 ?_)
    exact fun y hy => send_step F t i (a y hy) loc nofun
  | release j n numbers count π =>
    simp only [outerMove, Wp.elim_iff] at a ⊢
    refine ⟨fun _ => ⟨i, t⟩, fun o ho => ?_⟩
    have a := a.2 o ho
    simp only [Wp.ite_iff, Wp.bind_iff, Wp.pure_iff, Wp.post_iff] at a ⊢
    refine ⟨fun e => ⟨⟨(a.1 e).1, trivial⟩, fun r hr => ?_⟩, fun e => ⟨fun _ => send_step F t i ((a.2 e).1 trivial) (t.loc.still nofun) ?_, fun n => (n trivial).elim⟩⟩
    · have fm := (t.firm i.2).test hr
      have i₁ : Inv g C C' key s (B.after C (.test j o.view π) r) :=
        ⟨i.1, { i.2 with cleared := fun k v x y z => .inl (i.2.cleared k v x y z) }⟩
      have t₁ : Tight C key s (B.after C (.test j o.view π) r) := fm.tight i₁.2 t.loc
      exact ⟨fun y => send_step F t₁ i₁ (((a.1 e).2 r trivial).1 y) (t₁.loc.still nofun) (by rintro _ ⟨⟩; rfl), fun _ => ⟨i₁, t₁⟩⟩
    · rintro _ ⟨⟩; rfl
  | «show» j n k c =>
    simp only [outerMove, Wp.elim_iff, Wp.map_iff, Wp.post_iff] at a ⊢
    refine ⟨fun _ => ⟨i, t⟩, fun v hv => ⟨⟨(a.2 v hv).1, trivial⟩, fun r hr => ?_⟩⟩
    have i' : Inv g C C' key (if (r : Prop) then (True, s.onBook (s.desk.book.free j n k)) else (False, s)).2 B := (a.2 v hv).2 r trivial
    show Inv g C C' key (if (r : Prop) then (True, s.onBook (s.desk.book.free j n k)) else (False, s)).2 B ∧
      Tight C key (if (r : Prop) then (True, s.onBook (s.desk.book.free j n k)) else (False, s)).2 B
    split_ifs at i' ⊢ with e
    · refine ⟨i', t.quiet i i' (t.loc.fades (.frees t.loc fun o ho m lt => ⟨k, lt, ?_⟩))⟩
      simp only [Desk.shown, ho, Option.bind_some] at hv
      split_ifs at hv with z
      obtain rfl := Option.some.inj hv
      obtain ⟨oc, -⟩ := t.loc.opened j n o ho
      have ne : o.view.counts ≠ [] := fun y => by simp [View.sent, y] at z
      have l := ((t.loc.form j _ oc).2.2 ne).2.2.1
      have m : o.view.list.positions.length ≤ 16 := (t.loc.called j _ oc).2.2.1.2.2.1.trans (by unfold Profile.most; split_ifs <;> omega)
      have := hr e
      rwa [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    · exact ⟨i, t⟩
  | late x => cases x with
    | plus κ l k =>
      simp only [outerMove, Wp.map_iff, Wp.sample_iff] at a ⊢
      exact fun r hr => ⟨a r hr, t.quiet i (a r hr) (t.loc.booked (fun _ _ _ e => by cases e) hr)⟩
    | list j l =>
      simp only [outerMove, Wp.bind_iff, Wp.sample_iff, Wp.ite_iff, Wp.pure_iff] at a ⊢
      exact fun r hr => ⟨fun e => send_step F t i ((a r hr).1 e) (t.loc.booked (fun _ _ _ e => by cases e) hr) nofun,
        fun e => ⟨(a r hr).2 e, t.quiet i ((a r hr).2 e) (t.loc.booked (fun _ _ _ e => by cases e) hr)⟩⟩
    | number j n toss =>
      simp only [outerMove, Wp.bind_iff, Wp.sample_iff, Wp.elim_iff, Wp.pure_iff] at a ⊢
      exact fun r hr => ⟨fun e => ⟨(a r hr).1 e, t.quiet i ((a r hr).1 e) (t.loc.booked (fun _ _ _ e => by cases e) hr)⟩,
        fun o e => send_step F t i ((a r hr).2 o e) (t.loc.booked (fun _ _ _ e => by cases e) hr) nofun⟩
    | take j b w =>
      simp only [outerMove, Wp.pure_iff] at a ⊢
      split_ifs at a ⊢
      exacts [st nofun a, ⟨i, t⟩]
    | close | spend | restart => exact st nofun a
    | _ => exact ⟨i, t⟩

theorem partStrictly (always : PartAlways) : PartStrictly := fun p R C C' Q ν g key F => by
  refine ⟨⟨Loc.first, fun v => by simp [Done], nofun, nofun, nofun, fun l i => by simp [Shown, Done]⟩, fun x s B i t => ?_⟩
  have a := (always p R C C' Q ν g key F).2 x s B i
  rcases x with z | x
  · exact ⟨i, t⟩
  cases x with
  | key =>
    simp only [outerHost, outerTurn, Wp.sample_iff] at a ⊢
    exact fun r hr => ⟨a r hr, t.quiet i (a r hr) (t.loc.asks (fun _ _ _ e => by cases e) hr)⟩
  | share y =>
    simp only [outerHost, outerTurn, Wp.pure_iff] at a ⊢
    refine ⟨a, t.quiet i a ?_⟩
    split_ifs <;> exact t.loc
  | make y =>
    simp only [outerHost, outerTurn, Wp.map_iff, Wp.sample_iff] at a ⊢
    exact fun r hr => ⟨a r hr, t.quiet i (a r hr) (t.loc.asks (fun _ _ _ e => by cases y <;> cases e) hr)⟩
  | hold j y =>
    simp only [outerHost, outerTurn, Wp.pure_iff] at a ⊢
    refine ⟨a, t.quiet i a ?_⟩
    split_ifs
    exacts [t.loc.still nofun, t.loc]
  | move x => exact move_step F t i x a

end LargeTables.Wire.Ends
