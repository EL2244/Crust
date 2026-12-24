import Refine.Freshet.Proof.Links.Tags
/-! # A dealing that is taken is the one that was sent -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Whole.Frame Hid Whole.Take
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {m : Dealing.State Y.G} {s : State Y} {grp : prepare.shape.Group}
  {g : Group} {L : List Input} {lv : Fin Y.U → Bytes} {t t' : Kept Y} {v v' : Vault Y} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {c : Ask} {x : Local}

/-- The list holds the strings of the notes. -/
def Listed (g : Group) (L : List Input) (N : Fin Y.U → Party Y → Notes Y) : Prop := ∀ κ j, (N κ j).hashed ⊆ L ∧ ((N κ j).seeds ≠ [] → owns g j (N κ j) ⊆ L)
theorem after_hashed (n : Notes Y) (got x' y) : n.hashed ⊆ (n.after g l R got x c x' y).hashed := by
  unfold Notes.after; split <;> try first | exact fun _ => id | exact List.subset_cons_self .. | exact List.subset_append_right ..
  split <;> try exact fun _ => id
  split <;> first | exact fun _ => id | exact List.subset_append_right ..
theorem joined_of (H : Holds g L lv t v) {i e} (he : e ∈ (t.notes κ l).links i) : (t.notes κ l).seeds ≠ [] := by
  obtain ⟨y, hy, -⟩ := (H.sent κ l).1 i e he
  have := (H.sent κ l).2 (Option.isSome_of_mem hy)
  exact (H.loc κ l).2 fun c => by rw [c] at this; simp [rank] at this
theorem genuine_take (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (H : Holds (groupOf Y a grp) L lv t v) (nf : ¬ Faulty Y.O L)
    (ls : Listed (groupOf Y a grp) L t.notes) {z i front pc} (hx : t.hall.proc κ l = .dealt z) (S : Side (groupOf Y a grp) (t.notes κ) l (.dealt z))
    (ask : asked (groupOf Y a grp) (t.notes κ) κ l (.dealt z) (.take i front pc) ⊆ L) : let g := groupOf Y a grp; let f := bytes front.val
    ¬ (cut f g.headerLen 2592 ∈ v.onces.map (·.1) ∧ Y.O.verify 87 (cut f g.headerLen 2592) (sealedText Y.O g z.session.sid i.val f) (cut f (g.headerLen + 2592) 4627) = true ∧
      (cut f g.headerLen 2592, sealedText Y.O g z.session.sid i.val f) ∉ v.sealed) → Genuine g (t.notes κ) l (.dealt z) (.take i front pc) := by
  intro g f nb j hj hi v1 y hy ne
  have op : Take.Opens Y.O g z (j + 1) f (bytes pc.val) := by
    rcases take_cases Y.O (g := g) rfl S.1 j f (bytes pc.val) with ⟨-, e⟩ | ⟨c, -⟩
    · rw [hi, show Dealt.take _ _ z _ _ _ = _ from e z.held] at hy
      cases hy; exact (ne (by rw [v1]; rfl)).elim
    · exact c
  obtain ⟨-, -, -, named, top, life, ver⟩ := op
  have loc := (H.loc κ l).1
  rw [hx] at loc
  have jl : j ≠ l := fun c => by have := S.2.2.2; rw [← c, v1] at this; cases this
  simp only [asked, hi, Nat.add_sub_cancel, Vouch.partyAt_succ, Option.bind_some, frontStrings, List.cons_append, List.cons_subset] at ask
  obtain ⟨a1, a2, a3, a4, a5⟩ := ask
  rw [Nat.add_sub_cancel] at life
  obtain ⟨js, lj⟩ := (loc.2 j hj).2.resolve_left fun c => nf (.inr ⟨_, a1, life.symm.trans c⟩)
  obtain ⟨⟨kk, hk, e⟩, -⟩ := H.used κ j js
  have pk : kk.1 = cut f g.headerLen 2592 := (Prod.mk.inj (same_of nf (H.known kk hk) a1 (e.trans (lj.symm.trans life)))).2
  rw [hi] at nb
  obtain ⟨κ', j', u, hu, msg⟩ := H.sealed _ (not_not.1 fun c => nb ⟨List.mem_map.2 ⟨kk, hk, pk⟩, ver, c⟩)
  have fu := H.fronts κ' j' j' u hu
  obtain ⟨-, -, -, us, ul⟩ := (facts h hg κ').links j' j' u hu
  obtain ⟨n1, l1⟩ := (facts h hg κ).named l ((H.loc κ l).2 (by rw [hx]; nofun))
  have same := (Prod.mk.inj (same_of nf a3 ((ls κ' j').1 (fu.2.1 List.mem_cons_self)) (List.append_cancel_left msg))).2
  rw [List.append_assoc, List.append_assoc] at same
  obtain ⟨e1, same⟩ := List.append_inj same (by rw [ul, S.2.1.sid, l1])
  have big := h.ok.size.2
  obtain ⟨e2, hd⟩ := Oracle.le_inj (n := 1) (by have := j.isLt; omega) (by have := j'.isLt; omega) same
  obtain rfl : j = j' := Fin.ext (by omega)
  obtain rfl : κ = κ' := h.single _ _ _ n1 (by rw [← S.2.1.sid, e1, us]; exact ((facts h hg κ').named j (joined_of H hu)).1)
  obtain ⟨e, he, ef⟩ := fu.1 l
  obtain ⟨-, f1, f2, f3⟩ := H.fronts κ j l e he
  have room : 128 + 64 * l.val + 64 ≤ (groupOf Y a grp).headerLen := by
    have : l.val < (groupOf Y a grp).s.n := l.isLt
    unfold Group.headerLen Group.scoresAt Group.rootsAt; omega
  rw [← ef] at hd
  have dg : e.front.drop (g.headerLen + 7219) = f.drop (g.headerLen + 7219) := by
    refine (Prod.mk.inj (same_of nf ((ls κ j).1 (f1 (List.mem_cons_of_mem _ List.mem_cons_self))) a4 (f2.symm.trans (Eq.trans ?_ top)))).2
    have := congrArg (List.take 64) hd
    rwa [List.take_take, List.take_take, min_eq_left (by omega), eq_comm] at this
  have nm : cut (e.front.take g.headerLen) (128 + 64 * l.val) 64 = parcelDig Y.O (cut z.keys (64 * j.val) 64) (bytes pc.val) := by
    rw [← hd, cut, List.drop_take, List.take_take, min_eq_left (by change _ ≤ (groupOf Y a grp).headerLen - _; omega)]
    rwa [Prepare.Named, S.2.1.me.1, Nat.add_sub_cancel, Nat.add_sub_cancel] at named
  obtain ⟨-, d, dec⟩ := (f3 hl).resolve_left fun c => nf (.inr ⟨_, a2, nm.symm.trans c⟩)
  rw [← Joins.keys_at (g := g) rfl (t.notes κ l) (j := l) (l := j) fun c => jl (Fin.ext (by omega)), ← loc.1] at d
  rw [Option.mem_def.1 he] at a5
  have pc' := List.append_cancel_left (Prod.mk.inj (same_of nf (a5 List.mem_cons_self) a2 (d.symm.trans nm))).2
  exact ⟨e, he, ((facts h hg κ).links j l e he).2.2.2.1.trans (us.symm.trans e1.symm), by rw [frontStrings, frontStrings, hd, dg], pc', by rw [S.2.2.1, ← pc', dec]⟩
theorem takes_stay (hg : g.s = Y.s) {z : Dealt} (hon : z.session.group = g.mark) (calm : ∀ j ∉ Y.C, z.verdicts[j.val]! ≠ 2) (i front pc) :
    Leaves (fun r => ∃ y, r.1 = .dealt y ∧ y.keys = z.keys ∧ y.lives = z.lives ∧ ∀ j ∉ Y.C, y.verdicts[j.val]! ≠ 2) (serves g κ l R t (.dealt z) (.take i front pc)) := by
  have zero (j : ℕ) : ∀ i ∉ Y.C, (z.verdicts.set j 0)[i.val]! ≠ 2 := fun i hi c => calm i hi (by
    by_cases d : j = i.val
    · by_cases e : i.val < z.verdicts.length <;> simp [d, e] at c
    · simpa [List.getElem?_set, d] using c)
  simp only [serves, takes]
  cases hi : partyAt Y i.val with
  | none => exact ⟨z, by rw [plainly, under_take, take_eq _ hon, if_pos (hg ▸ partyAt_none hi)]; rfl, rfl, rfl, calm⟩
  | some j =>
    dsimp only
    split
    · rename_i hj
      have this (O : Oracles) : ∃ y, (under g κ l R O (.dealt z) (.take i front pc)).1 = .dealt y ∧ y.keys = z.keys ∧ y.lives = z.lives ∧ ∀ j ∉ Y.C, y.verdicts[j.val]! ≠ 2 := by
        rcases under_cases (κ := κ) (l := l) (R := R) O hg hon hi with ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨_, -, e⟩⟩ <;> refine ⟨_, congrArg Prod.fst (e z.held), rfl, rfl, ?_⟩
        · exact calm
        · exact fun i hi c => calm i hi (by
            have : j.val ≠ i.val := fun d => hi (Fin.ext d ▸ hj)
            simpa [Take.bad, List.getElem?_set, this] using c)
        · exact zero _
      refine leaves_any _ fun _ => leaves_any _ fun _ => ?_
      split
      · exact leaves_any _ fun _ => leaves_any _ fun _ => this _
      · exact this _
    · split
      · exact leaves_any _ fun _ => ⟨_, rfl, rfl, rfl, zero _⟩
      · rename_i c
        rcases under_cases (κ := κ) (l := l) (R := R) Y.O hg hon hi with ⟨-, e⟩ | ⟨o, -⟩
        · exact ⟨_, congrArg Prod.fst (e z.held), rfl, rfl, calm⟩
        · exact (c ((pass_iff hg hon hi).2 o)).elim
theorem quiet_take (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (H : Holds (groupOf Y a grp) L lv t v) (nf : ¬ Faulty Y.O L)
    (ls : Listed (groupOf Y a grp) L t.notes) {z i front pc} (hx : t.hall.proc κ l = .dealt z) (S : Side (groupOf Y a grp) (t.notes κ) l (.dealt z))
    (ask : asked (groupOf Y a grp) (t.notes κ) κ l (.dealt z) (.take i front pc) ⊆ L) : Quiet T a k m (groupOf Y a grp) L t v κ l R (.dealt z) (.take i front pc) := by
  have loc := (H.loc κ l).1
  rw [hx] at loc
  rw [Quiet, show covers _ κ l R (strip t) (stripL (Y := Y) (.dealt z)) (.take i front pc) = keep (.sealed ..) >>= fun _ => rebare <$> up (serves _ κ l R (strip t) _ _) from rfl,
    above_bind, above_keep, vault, Fix.pure, PMF.pure_map, PMF.pure_bind, up, ← Common.via_map, ← up, above_up,
    show rebare <$> serves _ κ l R (strip t) (stripL (Y := Y) (.dealt z)) _ = _ from takes_strip rfl S.1 S.2.1.len.2 i front pc, below_map, PMF.map_comp]
  refine coupled_fun fun r hr w hw => ?_
  rw [(PMF.mem_support_pure_iff ..).1 hw]
  obtain ⟨y, c, e1, e2, e3⟩ := below_leaves (takes_stay rfl S.1 (fun j hj => (loc.2 j hj).1) i front pc) _ hr
  refine meets_plain H (by trivial) hx (by rintro ⟨_, _, _, ⟨⟩, _⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun b =>
    ⟨genuine_take h hg hl H nf ls hx S ask fun d => b (.inr (.inl (.inr d))), by rw [c]; exact le_rfl, fun _ => nofun, nofun,
      loc_same (v := v) ?_ rfl (after_joined (x := .dealt z) nofun).2 (after_hashed ..), fun _ => .inl⟩
  rw [c]; exact ⟨e1 ▸ loc.1, fun j hj => ⟨e3 j hj, e2 ▸ (loc.2 j hj).2⟩⟩

end Refine.Freshet.Whole.Links
