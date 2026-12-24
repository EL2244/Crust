import Refine.Freshet.Proof.Links.Holds
/-! # The calls that draw no secret -/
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
open Whole.Frame Hid
open Refine.RangeKeys.Bridge (ofFn_get)
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {m : Dealing.State Y.G} {s : State Y} {grp : prepare.shape.Group}
  {g : Group} {L : List Input} {lv : Fin Y.U → Bytes} {t t' : Kept Y} {v v' : Vault Y} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {c : Ask} {x : Local}

/-! ## What the relation tells of the links of a state -/
structure Linked (N : Party Y → Notes Y) (l : Party Y) (ses : Session) (k : Links) : Prop where
  (me : ses.me = l + 1 ∧ k.me = l + 1) (sid : ses.sid = (N l).sid) (len : k.back.length = Y.s.n ∧ k.heard.length = Y.s.n)
  (back : ∀ j ∉ Y.C, k.heard[j.val]! = true → ∃ e ∈ (N j).links l, e.sid = ses.sid ∧ k.back[j.val]! = link Y.O e.sid (j + 1) (l + 1) e.secret)
  (linked : ∀ i : Party Y, if k.heard[i.val]! = true then i ≠ l ∧ pair ses.sid (i + 1) (l + 1) <+: k.back[i.val]! else k.back[i.val]! = zeros 98)
def Out (N : Party Y → Notes Y) (l : Party Y) (k : Links) : Prop :=
  k.out.length = Y.s.n ∧ ∀ j : Party Y, ∃ e ∈ (N l).links j, k.out[j.val]! = link Y.O e.sid (l + 1) (j + 1) e.secret
theorem held_linked {N p z x ses} (hg : g.s = Y.s) (H : HeldRel T a g κ l N p z x) (ok : x.Ok g ses) (se : SessionRel g κ l (N l) ses) :
    Linked N l ses z.links ∧ Out N l z.links := by
  have sid : ses.sid = (N l).sid := congrArg Session.sid se
  obtain ⟨-, o, b, h⟩ := ok.2.2.2.2.2.1
  rw [H.same.2.2.1]
  refine ⟨⟨⟨congrArg Session.me se, H.out.1⟩, sid, ⟨hg ▸ b, hg ▸ h⟩, fun j hj c => ?_, sid ▸ H.linked⟩, hg ▸ o, fun j => (H.out.2 j).imp fun _ c => ⟨c.1, c.2.2⟩⟩
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun d => by simpa [c] using (H.none j d).2.2.2.2.2
  obtain ⟨_, _, -, -, -, -, -, -, kind⟩ := H.some j y hy
  rw [if_neg hj] at kind
  obtain ⟨-, -, -, -, -, e, he, es, -, key⟩ := kind
  have := H.linked j
  rw [if_pos c] at this
  exact ⟨e, he, sid ▸ es, key this.1⟩
def Side (g : Group) (N : Party Y → Notes Y) (l : Party Y) : Local → Prop
  | .dealt z => z.session.group = g.mark ∧ Linked N l z.session z.held.links ∧ z.seeds = (N l).seeds ∧ z.verdicts[l.val]! = 0
  | .checked z => Linked N l z.session z.held.links ∧ Out N l z.held.links
  | .echoed z => Linked N l z.session z.held.links ∧ Out N l z.held.links
  | .spared z => (Linked N l z.earlier.session z.earlier.held.links ∧ Out N l z.earlier.held.links) ∧ z.earlier.held.sieves.length = Y.s.n ∧
      ∀ j : Party Y, j.val + 1 ∈ z.earlier.counted → j ∉ Y.C → ∃ e ∈ (N j).links l,
        e.sid = z.earlier.session.sid ∧ (z.earlier.held.links.heard[j.val]! = true ∨ j = l)
  | .planned z => Linked N l z.earlier.earlier.session z.earlier.earlier.held.links ∧ Plans (N l) z.digest
  | .opened z => Linked N l z.session z.links
  | .greeted _ => False
  | _ => True
theorem side (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) : Side (groupOf Y a grp) (t.notes κ) l (t.hall.proc κ l) := by
  have L := lifts h hg κ hl
  have G := Whole.Frame.good h hg κ l
  generalize s.hall.proc κ l = p at L G
  generalize t.hall.proc κ l = z at L
  cases p <;> cases z <;> first | exact L.elim | trivial | skip
  · obtain ⟨e, se, sd, H, vd, -, own⟩ := L
    rw [e]; exact ⟨G.1, (held_linked rfl H G.2.1.2.1 se).1, sd.symm, (vd l).2 own⟩
  · obtain ⟨e, se, H, -⟩ := L
    rw [Side, e]; exact held_linked rfl H G.2.2.1 se
  · rw [Side, L.1.session.2]; exact held_linked rfl L.1.held G.2.1.2.1 L.1.session.1
  · have H := L.1.earlier.held
    rw [Side, L.1.earlier.session.2, L.1.earlier.same.1, H.same.2.2.2]
    refine ⟨held_linked rfl H G.2.1.1.2.1 L.1.earlier.session.1, G.2.1.1.2.1.2.2.2.2.1, fun j hc hj => ?_⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun c => G.2.1.1.2.2.2.2 _ hc (H.none j c).2.1
    obtain ⟨_, _, -, -, -, -, heard, -, kind⟩ := H.some j y hy
    rw [if_neg hj] at kind
    obtain ⟨-, -, -, -, -, e, he, es, -⟩ := kind
    exact ⟨e, he, es.trans (congrArg Session.sid L.1.earlier.session.1).symm, H.same.2.2.1 ▸ (Classical.em (j = l)).symm.imp_left heard⟩
  · obtain ⟨S, -, e, ⟨_, -, -, -, -, -, -, -, -, -, req, d, hs, -⟩, -⟩ := L
    rw [Side, S.earlier.session.2, e]
    exact ⟨(held_linked rfl S.earlier.held G.2.1.1.1.2.1 S.earlier.session.1).1, _, hs, d⟩
  · have se := L.session
    have sid := congrArg Session.sid se
    obtain ⟨b, -, c, d⟩ := G.2.1.2.1
    rw [Side, L.same.1, L.same.2.1]
    exact ⟨⟨congrArg Session.me se, b.trans (congrArg Session.me se)⟩, sid, ⟨c, d⟩, fun j hj c => (L.back j hj c).imp fun e c => ⟨c.1, sid ▸ c.2.1, c.2.2⟩, sid ▸ L.linked⟩
theorem key_back (H : Holds g L lv t v) {ses k} (K : Linked (t.notes κ) l ses k) {j : Party Y} (hl : l ∉ Y.C) (hj : j ∉ Y.C) (c : k.heard[j.val]! = true) :
    v.key (κ, j, l) = some k.back[j.val]! := by
  obtain ⟨e, he, -, b⟩ := K.back j hj c
  obtain ⟨y, hy, e1, e2⟩ := (H.sent κ j).1 l e he
  simp only [Vault.key, if_neg hl, Option.mem_def.1 hy, Option.bind_some, e1, e2, b, Option.map_some]
theorem key_out (H : Holds g L lv t v) {k} (K : Out (t.notes κ) l k) {j : Party Y} (hj : j ∉ Y.C) : v.key (κ, l, j) = some k.out[j.val]! := by
  obtain ⟨e, he, b⟩ := K.2 j
  obtain ⟨y, hy, e1, e2⟩ := (H.sent κ l).1 j e he
  simp only [Vault.key, if_neg hj, Option.mem_def.1 hy, Option.bind_some, e1, e2, b, Option.map_some]

/-! ## The relation after a call -/
/-- No guess names the secret of a new link. -/
def Early (t t' : Kept Y) (v : Vault Y) : Prop := ∀ κ l m, ∀ e ∈ (t'.notes κ l).links m, (t.notes κ l).links m = none →
  pair e.sid (l + 1) (m + 1) ++ e.secret ∉ v.tried
def Post (g : Group) (L : List Input) (t : Kept Y) (v : Vault Y) (t' : Kept Y) (v' : Vault Y) : Prop :=
  (∀ L', L ⊆ L' → (t'.hall.pool.getLast?.toList.flatMap fun e => lifeOf Y.O e.2) ⊆ L' → ∃ lv, Holds g L' lv t' v') ∧ v'.tried = v.tried ∧ Early t t' v
/-- The vault is broken, or the reduction stops, or both sides agree. -/
def Meets (g : Group) (L : List Input) (κ : Fin Y.U) (l : Party Y) (t : Kept Y) (v : Vault Y) (x : Local) (c : Ask) (R R' : Fresh Y)
    (r : Served Y × Dealing.State Y.G) (w : (Served Y × Dealing.State Y.G) × Vault Y) : Prop :=
  w.2.Broken ∨ Later c ∧ r.1.2.2.2.2.Stopped ∨ w.2.tried = v.tried ∧ Genuine g (t.notes κ) l x c ∧
    if t.hall.Admits κ c r.1.1 then w.1 = (stripV r.1, r.2) ∧ (Deals x c r.1.1 → R'.seed = R.seed ∧ R'.grain = R.grain ∧ R'.leaf = R.leaf) ∧
      Post g L t v (relayed g κ l R t x c r.1) w.2
    else ¬ t.hall.Admits κ c w.1.1.1 ∧ w.1.2 = r.2 ∧ w.2 = v
omit [Lock] in
theorem coupled_fun {α β : Type} {S : α → β → Prop} {p : PMF α} {f : α → PMF β} (h : ∀ x ∈ p.support, ∀ y ∈ (f x).support, S x y) :
    Coupled S 1 0 p (p.bind f) := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_bind]
  exact mean_mono _ fun x hx => le_mean _ fun y hy => hF x y (h x hx y hy)
variable (T a k m g L κ l t v R) in
abbrev Quiet (x : Local) (c : Ask) : Prop := Coupled (Meets g L κ l t v x c R R) 1 0 (below T a k (serves g κ l R t x c) m)
  (above T a k (covers g κ l R (strip t) (stripL (Y := Y) x) c) m v)
/-- A later call that is no dealing. -/
theorem meets_plain (H : Holds g L lv t v) (hc : Later c) {r : Served Y × Dealing.State Y.G} (hx : t.hall.proc κ l = x) (nd : ¬ Deals x c r.1.1)
    (same : v'.onces = v.onces ∧ v'.seeds = v.seeds ∧ v'.tried = v.tried ∧ v'.sent = v.sent ∧ v'.sealed = v.sealed)
    (rest : ¬ v'.Broken → let n := (t.notes κ l).after g l R r.1.2.2.2.1 x c r.1.1 (replyOf r.1.2.1)
      Genuine g (t.notes κ) l x c ∧ rank x ≤ rank r.1.1 ∧ (r.1.1 ≠ .idle → x ≠ .idle) ∧ (∀ z, x ≠ .greeted z) ∧ Loc g v' (lv κ) (update (t.notes κ) l n) l r.1.1 ∧
      ∀ e ∈ v'.tagged, e ∈ v.tagged ∨ ∃ j, e.1 = (κ, l, j) ∧ if e.2.1 then 5 ≤ rank r.1.1 ∧ ∃ k ∈ v'.key e.1, n.columns j = e.2.2 ++ stamp Y.O k e.2.2
        else e.2.2 ∈ n.echoed) : Meets g L κ l t v x c R R r ((stripV r.1, r.2), v') := by
  by_cases b : v'.Broken
  · exact .inl b
  obtain ⟨gen, up, idle, ng, loc, tagged⟩ := rest b
  have lk := (after_keeps (g := g) (l := l) (R := R) (R' := R) nd (t.notes κ l) r.1.2.2.2.1 (replyOf r.1.2.1)).1
  refine .inr (.inr ⟨same.2.2.1, gen, ?_⟩)
  rw [if_pos (admits_later hc ..)]
  refine ⟨rfl, fun d => (nd d).elim, fun L' s _ => ⟨lv, (H.mono s).plain (leave_later hc ..) rfl b same (hx ▸ up) (hx ▸ idle)
    ⟨(after_joined ng).2, ?_, ?_, ?_, lk⟩ loc tagged⟩, same.2.2.1, fun κ' j i e he c => ?_⟩
  · unfold Notes.after; split <;> try first | exact fun _ => id | exact List.subset_cons_self .. | exact List.subset_append_right ..
    split <;> try exact fun _ => id
    split <;> first | exact fun _ => id | exact List.subset_append_right ..
  · unfold Notes.after; split <;> try first | exact fun _ => id | exact List.subset_cons_self ..
    split <;> try exact fun _ => id
    split <;> exact fun _ => id
  · rw [hx]; intro five; unfold Notes.after; split <;> try first | rfl | exact absurd five (by simp [rank])
  · rw [(relayed_same nd κ' j).1, c] at he; cases he
theorem loc_same {N : Party Y → Notes Y} {n y} (h : Loc g v (lv κ) N l y) (e : v'.onces = v.onces) (h1 : n.seeds = (N l).seeds) (h2 : (N l).hashed ⊆ n.hashed) :
    Loc g v' (lv κ) (update N l n) l y := h.keep (fun _ _ c => ⟨c.1, e ▸ c.2⟩) (by rw [update_self]; exact ⟨h1, h2⟩) fun j c => by
  by_cases d : j = l
  · rw [d, update_self, h1]; exact d ▸ c
  · rwa [update_of_ne d]
/-- The call does not touch the vault. -/
theorem quiet_up (H : Holds g L lv t v) (hc : Later c) (hx : t.hall.proc κ l = x) (e : covers g κ l R (strip t) (stripL (Y := Y) x) c = up (stripV <$> serves g κ l R t x c))
    (gen : Genuine g (t.notes κ) l x c) (ng : ∀ z, x ≠ .greeted z) (next : Leaves (fun r => ¬ Deals x c r.1 ∧ rank x ≤ rank r.1 ∧ (r.1 ≠ .idle → x ≠ .idle) ∧
      Loc g v (lv κ) (update (t.notes κ) l ((t.notes κ l).after g l R r.2.2.2.1 x c r.1 (replyOf r.2.1))) l r.1) (serves g κ l R t x c)) :
    Quiet T a k m g L t v κ l R x c := by
  rw [Quiet, e, above_up, below_map, PMF.map_comp]
  refine coupled_fun fun r hr w hw => ?_
  obtain ⟨nd, up, idle, loc⟩ := below_leaves next r hr
  rw [(PMF.mem_support_pure_iff ..).1 hw]
  exact meets_plain H hc hx nd ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ => ⟨gen, up, idle, ng, loc, fun _ => .inl⟩
theorem quiet_off (H : Holds g L lv t v) (hc : Later c) (hx : t.hall.proc κ l = x) (ng : ∀ z, x ≠ .greeted z) (o : ¬ Offered x c) :
    Quiet T a k m g L t v κ l R x c := by
  refine quiet_up H hc hx ?_ ?_ ng ?_
  · cases x <;> cases c <;> first | exact (o trivial).elim | rfl
  · cases x <;> cases c <;> first | exact (o trivial).elim | trivial
  · rw [serves_none o]
    refine ⟨fun ⟨_, _, _, e, e', _⟩ => o (e ▸ e' ▸ trivial), le_rfl, id, ?_⟩
    dsimp only [plainly]
    rw [after_same _ o, update_eq_self, ← hx]; exact (H.loc κ l).1
theorem voter_stays (τ h c) : Leaves (fun r => r.1 = .gone ∨ ∃ h', r.1 = .voter τ h') (serves g κ l R t (.voter τ h) c) := by
  have cs (final p M u first) : Leaves (fun r => r.1 = .gone ∨ ∃ h', r.1 = .voter τ h') (Whole.cast g κ l t τ h final p M u first) := by
    unfold Whole.cast
    split
    · exact .inr ⟨_, rfl⟩
    dsimp only
    split
    · split; exacts [.inr ⟨_, rfl⟩, .inl rfl]
    · exact leaves_map _ fun _ => .inr ⟨_, rfl⟩
  cases c <;> try exact .inr ⟨_, rfl⟩
  · show Leaves _ (notarizes ..)
    unfold notarizes
    split
    · exact .inr ⟨_, rfl⟩
    · exact leaves_any _ fun _ => leaves_any _ fun _ => cs ..
  · show Leaves _ (finalizes ..)
    unfold finalizes
    dsimp only
    refine leaves_any _ fun _ => leaves_any _ fun _ => ?_
    split
    · exact .inr ⟨_, rfl⟩
    split
    · exact .inl rfl
    refine leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => ?_
    split
    · exact .inr ⟨_, rfl⟩
    · exact cs ..
  · rename_i final view
    have : ∃ h', (under g κ l R Y.O (.voter τ h) (.pass final view)).1 = .voter τ h' := by
      simp only [under, step, next]; split <;> exact ⟨_, rfl⟩
    show (passes ..).1 = _ ∨ ∃ _, (passes ..).1 = _
    unfold passes
    split
    · split; exacts [.inr this, .inl rfl]
    · exact .inr this
theorem quiet_voter (H : Holds g L lv t v) (hc : Later c) {τ h} (hx : t.hall.proc κ l = .voter τ h) : Quiet T a k m g L t v κ l R (.voter τ h) c := by
  refine quiet_up H hc hx ?_ (by cases c <;> trivial) nofun (leaves_mono (voter_stays τ h c) fun r hr => ?_)
  · rw [← voter_strip]; cases c <;> rfl
  have loc := (H.loc κ l).1
  rw [hx] at loc
  have e (y got u) : (t.notes κ l).after g l R got (.voter τ h) c y u = t.notes κ l := by cases c <;> cases y <;> rfl
  rw [e, update_eq_self]
  rcases hr with e | ⟨_, e⟩ <;> rw [e]
  · exact ⟨by rintro ⟨_, _, _, ⟨⟩, _⟩, le_rfl, fun _ => nofun, trivial⟩
  · exact ⟨by rintro ⟨_, _, _, ⟨⟩, _⟩, le_rfl, fun _ => nofun, loc⟩
theorem quiet_check (H : Holds g L lv t v) {z} (hx : t.hall.proc κ l = .dealt z) : Quiet T a k m g L t v κ l R (.dealt z) .check := by
  have loc := (H.loc κ l).1
  rw [hx] at loc
  exact quiet_up H trivial hx (congrArg up (check_strip fun j hj => (loc.2 j hj).1)) trivial nofun
    ⟨by rintro ⟨_, _, _, ⟨⟩, _⟩, by simp [plainly, under, step, rank], fun _ => nofun, trivial⟩
theorem quiet_show (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (H : Holds (groupOf Y a grp) L lv t v) {z d}
    (hx : t.hall.proc κ l = .spared z) : Quiet T a k m (groupOf Y a grp) L t v κ l R (.spared z) (.show d) := by
  have S := side (κ := κ) h hg hl
  rw [hx] at S
  refine quiet_up H trivial hx (congrArg up (show_strip h.ok rfl hl d (sieved h hg hl hx) (fun j e he => ?_) S.1.1.me.1 S.2.2
    (fun j hj => by rw [(h.corrupt κ j hj).1]; rfl) S.2.1)) trivial nofun ?_
  · obtain ⟨e, he', rfl⟩ := Option.mem_map.1 he
    exact ((facts h hg κ).links j l e he').2.2.2.2
  · simp only [serves, Show.under_show]
    exact ⟨by rintro ⟨_, _, _, ⟨⟩, _⟩, le_rfl, fun _ => nofun, trivial⟩

end Refine.Freshet.Whole.Links
