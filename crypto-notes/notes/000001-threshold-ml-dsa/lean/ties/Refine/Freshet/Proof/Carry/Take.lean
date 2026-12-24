import Refine.Freshet.Proof.Carry.Take.Ends
/-! # Taking a dealing -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y}
namespace Take
open Oracle Frame
open Refine.RangeKeys (get_set!)
variable {g : Group} {grp : prepare.shape.Group} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {R : Fresh Y} {p p' : Proc} {r : Told}
  {i : Usize} {front pc : Slice U8} {j : Party Y} {x : Dealt} {zh : Held}

/-- The service of a dealing from a corrupt dealer, with the true answers of the tables. -/
theorem below_corrupt (hj : j ∈ Y.C) (hi : partyAt Y i.val = some j) (out) : let c := Ask.take i front pc; let n := t.notes κ l
    let h := parcelHolding g n.sid j l (bytes pc.val) n.seeds[j.val]!; let got := gotOf g T out κ l c
    let y := under g κ l R (marked Y.O (corruptMark g T κ j l n (cut x.keys (64 * j.val) 64) (bytes front.val) (bytes pc.val))) (.dealt x) c
    below T a k (serves g κ l R t (.dealt x) c) m = below T a k (if x.verdicts[j.val]! = 1 ∧ y.2 = some (.ok ([[0]], none)) then do
      let _ ← move (.submit κ j ⟨got.2, 0, 0, rootsIn (bytes front.val), fun _ => h.1, fun _ => h.2, got.1.2, (bytes front.val).take g.scoresAt⟩)
      let _ ← ask κ l (.give j)
      pure (y.1, y.2, none, got, t) else pure (y.1, y.2, none, got, t)) m := by
  intro c n h got y
  rw [show serves g κ l R t (.dealt x) c = takes g κ l R t x c i.val (bytes front.val) (bytes pc.val) from rfl, takes]
  simp only [hi, if_pos hj]
  rw [below_bind, below_fetch _ _ _ _ _ (by simp [Callable, hj, headerPoint]), PMF.pure_bind]
  generalize e₁ : (fun z => if z ∈ [Point.salt κ j l, headerPoint g κ j (bytes front.val)] then T z else blank Y z : Y.Table) = T₁
  have f₁ : T₁ (.salt κ j l) = T _ := by rw [← e₁]; exact if_pos (by simp)
  have f₂ : T₁ (headerPoint g κ j (bytes front.val)) = T _ := by rw [← e₁]; exact if_pos (by simp)
  dsimp only
  rw [f₁, f₂, below_bind, below_fetch _ _ _ _ _ (by simp [Callable]), PMF.pure_bind]
  generalize e₂ : (fun z => if z ∈ [Point.root κ j l (T (.salt κ j l)) h.1 h.2, .weights κ j (T (headerPoint g κ j (bytes front.val)))]
    then T z else T₁ z : Y.Table) = T₂
  have g₁ : T₂ (.salt κ j l) = T _ := by rw [← e₂]; dsimp only; rw [f₁, ite_self]
  have g₂ : T₂ (headerPoint g κ j (bytes front.val)) = T _ := by rw [← e₂]; dsimp only; rw [f₂, ite_self]
  have g₃ : T₂ (.root κ j l (T (.salt κ j l)) h.1 h.2) = T _ := by rw [← e₂]; exact if_pos (by simp)
  have g₄ : T₂ (.weights κ j (T (headerPoint g κ j (bytes front.val)))) = T _ := by rw [← e₂]; exact if_pos (by simp)
  have mark (key) : corruptMark g T₂ κ j l n key (bytes front.val) (bytes pc.val) = corruptMark g T κ j l n key (bytes front.val) (bytes pc.val) := by
    unfold corruptMark rootOf; dsimp only; rw [g₁, g₂, g₃, g₄]
  have e : gotOf g T₂ 0 κ l c = got := by simp only [got, c, gotOf, hi, Option.map_some, Option.getD_some, if_pos hj, g₂]
  dsimp only
  rw [mark, e]

theorem take_cases (O : Oracles) (hg : g.s = Y.s) (hon : x.session.group = g.mark) (j : Party Y) (front pc : Bytes) :
    let take (zh : Held) := Dealt.take O g { x with held := zh } (j + 1) front pc; let s := x.session
    let got := receive O g s.shape s.sid (j + 1) s.me (front.take g.headerLen) pc x.seeds[j.val]!
    (¬ Opens O g x (j + 1) front pc ∧ ∀ zh, take zh = .ok (x.verdicts[j.val]!.val, { x with held := zh })) ∨ Opens O g x (j + 1) front pc ∧
      (((∀ u, got ≠ .ok u) ∧ ∀ zh, take zh = .ok (2, bad { x with held := zh } j pc)) ∨ ∃ u, got = .ok u ∧ ∀ zh, take zh = .ok (0,
        good { x with held := zh } j (front.drop (g.headerLen + 7219)) (headerDig O s.sid (j + 1) (front.take g.headerLen)) u)) := by
  intro take s got
  have mem : j.val + 1 ∈ g.s.parties := Freshet.mem_parties.2 ⟨by omega, by rw [hg]; exact j.isLt⟩
  have e (zh) := (take_eq O (x := { x with held := zh }) hon (j + 1) front pc).trans (if_neg (not_not.2 mem))
  by_cases c : Opens O g x (j + 1) front pc
  · cases hu : got with
    | error _ => exact .inr ⟨c, .inl ⟨nofun, fun zh => (e zh).trans (by rw [if_pos (by exact c)]; exact congrArg _ (by erw [show receive _ _ _ _ _ _ _ _ _ = _ from hu]; rfl))⟩⟩
    | ok u => exact .inr ⟨c, .inr ⟨u, rfl, fun zh => (e zh).trans (by rw [if_pos (by exact c)]; exact congrArg _ (by erw [show receive _ _ _ _ _ _ _ _ _ = _ from hu]; rfl))⟩⟩
  · exact .inl ⟨c, fun zh => (e zh).trans (by rw [if_neg (by exact c)]; rfl)⟩
def say (v : Fin 256) : Told := some (.ok ([[v]], none))
theorem say_inj {v w : Fin 256} (h : say v = say w) : v = w := by cases h; rfl
theorem under_cases (O : Oracles) (hg : g.s = Y.s) (hon : x.session.group = g.mark) (hi : partyAt Y i.val = some j) :
    let run (zh : Held) := under g κ l R O (.dealt { x with held := zh }) (.take i front pc); let s := x.session
    let front := bytes front.val; let pc := bytes pc.val
    let got := receive O g s.shape s.sid (j + 1) s.me (front.take g.headerLen) pc x.seeds[j.val]!
    (¬ Opens O g x (j + 1) front pc ∧ ∀ zh, run zh = (.dealt { x with held := zh }, say x.verdicts[j.val]!)) ∨ Opens O g x (j + 1) front pc ∧
      (((∀ u, got ≠ .ok u) ∧ ∀ zh, run zh = (.dealt (bad { x with held := zh } j pc), say 2)) ∨ ∃ u, got = .ok u ∧ ∀ zh, run zh = (.dealt
        (good { x with held := zh } j (front.drop (g.headerLen + 7219)) (headerDig O s.sid (j + 1) (front.take g.headerLen)) u), say 0)) := by
  have one (v : Fin 256) : le 1 v.val = [v] := by simp [le]
  intro run s front pc got
  refine (take_cases O hg hon j front pc).imp (And.imp_right fun tk zh => ?_)
    (And.imp_right (Or.imp (And.imp_right fun tk zh => ?_) (Exists.imp fun u => And.imp_right fun tk zh => ?_))) <;>
    (simp only [run]; rw [under_take, partyAt_some hi, show Dealt.take _ _ _ _ _ _ = _ from tk zh, say, ← one]; rfl)
omit [Lock] in
theorem complains {v : Bytes} {j : ℕ} (v1 : v[j]! = 1) (i : ℕ) : (v.set j 2)[i]! = 0 ↔ v[i]! = 0 := by
  have lt : j < v.length := by
    by_contra c
    rw [getElem!_neg v j c] at v1; cases v1
  rw [get_set! _ _ _ _ lt]; split
  · rename_i e; rw [e, v1]; decide
  · rfl

theorem held_ok (h : Rel T a k s t m) (hg : s.group = some grp) (hp : (s.hall.proc κ l).read = .dealt x) :
    x.held.Ok (groupOf Y a grp) x.session := by
  have G := Frame.good h hg κ l
  generalize s.hall.proc κ l = p at hp G
  cases p <;> cases hp
  exact G.2.1.2.1

section Cases
variable (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (hp : (s.hall.proc κ l).read = .dealt x)
  (hz : t.hall.proc κ l = .dealt { x with held := zh })
include h hg hl hp hz
/-- No verdict turns good. -/
theorem still {v : Bytes} {cs : List Bytes} {got} (same : ∀ j : Party Y, v[j.val]! = 0 ↔ x.verdicts[j.val]! = 0) (hr : signedOf r = none) :
    let g := groupOf Y a grp; let p := s.hall.proc κ l; let c := Ask.take i front pc
    p'.read = .dealt { x with verdicts := v, complaints := cs } → p'.Good g →
    ∀ u ∈ (PMF.pure (((.dealt { x with held := zh, verdicts := v, complaints := cs }, r, none, got, t) : Served Y), m)).support,
      u.1.2.1 = r ∧ u.1.2.2.1 = (closed g T a s κ l c R p p' r).1 ∧
      Rel T a k (closed g T a s κ l c R p p' r).2 (relayed g κ l R t (t.hall.proc κ l) c u.1) u.2 := by
  intro g p c hp' good'
  have cl := closed_take (g := g) (T := T) (a := a) (s := s) (κ := κ) (l := l) (i := i) (front := front) (pc := pc) (R := R) (r := r)
    hp hp' (.inr ⟨_, rfl⟩)
  have after (n : Notes Y) (got) (zh : Held) (reply) : n.after g l R got (.dealt { x with held := zh }) c
      (.dealt { x with held := zh, verdicts := v, complaints := cs }) reply = n := by
    rw [after_take]; split
    · rw [if_neg fun c => by rw [(same _).1 c.2] at c; cases c.1]
    · rfl
  have L := lifts h hg κ hl
  rw [hp, hz] at L
  obtain ⟨-, ses, seeds, H, ver, rest⟩ := L
  refine quiet h hg hl (c := c) trivial good' (by rw [cl]) (by rw [cl]; exact ⟨rfl, rfl, rfl⟩) (fun n got => ?_) (fun n got => ?_) ?_ hr
  · rw [hp, hp']; exact after n got x.held _
  · rw [hz]; exact after n got zh _
  · rw [hp']; exact ⟨rfl, ses, seeds, H, fun j => (same j).trans (ver j), rest⟩
theorem corrupt (hj : j ∈ Y.C) (hi : partyAt Y i.val = some j) : let g := groupOf Y a grp; let p := s.hall.proc κ l; let c := Ask.take i front pc
    p'.Good g → (p'.read, r) = under g κ l R (oraclesFor g T a s κ l R (.dealt x) c) (.dealt x) c → (closed g T a s κ l c R p p' r).2.sound →
    ∀ u ∈ (below T a k (serves g κ l R t (.dealt { x with held := zh }) c) m).support,
      u.1.2.1 = r ∧ u.1.2.2.1 = (closed g T a s κ l c R p p' r).1 ∧
      Rel T a k (closed g T a s κ l c R p p' r).2 (relayed g κ l R t (t.hall.proc κ l) c u.1) u.2 := by
  intro g p c good' e sound
  have L := lifts h hg κ hl
  have G := held_ok h hg hp
  rw [hp, hz] at L
  obtain ⟨-, ses, seeds, H, ver, before, own⟩ := L
  have hs := sizes h.ok (g := g) rfl κ
  rw [below_corrupt hj hi fun j => DealOut.got (outOf T a.2 κ j)]
  generalize hM : corruptMark g T κ j l (t.notes κ l) (cut x.keys (64 * j.val) 64) (bytes front.val) (bytes pc.val) = M
  have names : Only M ["freshet/parcel", "freshet/weights"] := hM ▸ only_corrupt _ _ _ _ _ _
  have eO : oraclesFor g T a s κ l R (.dealt x) c = tabled a T κ (t.notes κ l).sid [] 0 M := by
    simp only [oraclesFor, c, hi, if_pos hj, h.notes, hM]
  rw [eO, under_take, (tabled_marked names.mono).take, ← under_take (κ := κ) (l := l) (R := R)] at e
  rcases under_cases (x := x) (front := front) (pc := pc) (marked Y.O M) (g := g) rfl (by rw [ses]) hi with
    ⟨-, tk⟩ | ⟨op, ⟨-, tk⟩ | ⟨u, hu, tk⟩⟩ <;>
    obtain ⟨e', rfl⟩ := Prod.mk.inj (e.trans (tk x.held)) <;> rw [show under _ _ _ _ _ _ _ = _ from tk zh]
  · rw [if_neg fun c => by have := say_inj c.2; rw [show x.verdicts[j.val]! = 1 from c.1] at this; exact absurd this (by decide), below_pure]
    exact still h hg hl hp hz (fun _ => .rfl) rfl e' good'
  · rw [if_neg fun c => absurd (say_inj c.2) (by decide), below_pure]
    exact still h hg hl hp hz (fun _ => complains op.1 _) rfl e' good'
  obtain ⟨v1, len, -, named, sealed, -⟩ := op
  have fresh : (t.notes κ l).got j = none := Option.not_isSome_iff_eq_none.1 fun c => by
    have := (ver j).2 c; rw [show x.verdicts[j.val]! = 1 from v1] at this; cases this
  have A := marked_agree (O := Y.O) names ["freshet/stream", "freshet/digests", "freshet/header"]
  have sid : x.session.sid = (t.notes κ l).sid := by rw [ses]
  rw [A.headerDig, sid] at e' ⊢
  rw [A.digestsDig] at sealed
  rw [ses] at hu len named
  rw [← seeds] at hu
  obtain ⟨lo, hi', pass, pre⟩ := corrupt_passes h.ok rfl hs A.mono (fun y => marked_hit names.mono (hM ▸ corrupt_weights ..)) hu
  have root := fix_cut (named.trans (parcelDig_read (marked_hit names.mono (hM ▸ corrupt_parcel ..))))
  have got : gotOf g T (fun j => DealOut.got (outOf T a.2 κ j)) κ l c = ((T (headerPoint g κ j (bytes front.val)),
      scoresIn g (j + 1) (bytes front.val)), digestsIn ((bytes front.val).drop (g.headerLen + 7219))) := by
    simp only [c, gotOf, hi, Option.map_some, Option.getD_some, if_pos hj]; rw [partyAt_some hi]; rfl
  rw [Shape.frontLen, hs.keyLots] at len
  rw [if_pos ⟨v1, rfl⟩, got, below_give T a k hl hj (H.none j fresh).1 (by exact root.symm) (by exact pass)]
  exact took h hg hl hp hz hi v1 _ e' good' sound got (held_took H rfl G (fun c => hl (c ▸ hj)) lo hi'
    (digests_flat (by rw [List.length_drop, len, Nat.add_sub_cancel_left])) sealed (show g.headerLen ≤ _ by omega) pre ⟨rfl, rfl⟩ (by rw [if_pos hj]; exact ⟨rfl, rfl, rfl⟩))
theorem honest (hj : j ∉ Y.C) (hi : partyAt Y i.val = some j) : let g := groupOf Y a grp; let p := s.hall.proc κ l; let c := Ask.take i front pc
    p'.Good g → (p'.read, r) = under g κ l R (oraclesFor g T a s κ l R (.dealt x) c) (.dealt x) c → (closed g T a s κ l c R p p' r).2.sound →
    ∀ u ∈ (below T a k (serves g κ l R t (.dealt { x with held := zh }) c) m).support,
      u.1.2.1 = r ∧ u.1.2.2.1 = (closed g T a s κ l c R p p' r).1 ∧
      Rel T a k (closed g T a s κ l c R p p' r).2 (relayed g κ l R t (t.hall.proc κ l) c u.1) u.2 := by
  intro g p c good' e sound
  have L := lifts h hg κ hl
  have G := held_ok h hg hp
  rw [hp, hz] at L
  obtain ⟨-, ses, seeds, H, ver, before, own⟩ := L
  have hs := sizes h.ok (g := g) rfl κ
  have hon : x.session.group = g.mark := by rw [ses]
  have sid : x.session.sid = (t.notes κ l).sid := by rw [ses]
  generalize hM : (((t.notes κ j).links l).elim (fun _ _ => none) fun e => .any [streamMark e.sid e.secret j l (s.streams κ j l), e.leaves j l,
    weightMark (T (.weights κ j (outOf T a.2 κ j).hd))] : Mark) = M
  have names : Only M ["freshet/stream", "freshet/grain", "freshet/leaf", "freshet/weights"] := by
    rw [← hM]; cases (t.notes κ j).links l; exacts [only_none, only_taker _ _ _ _ _]
  have eO : oraclesFor g T a s κ l R (.dealt x) c = tabled a T κ (t.notes κ l).sid [] 0 M := by
    simp only [oraclesFor, c, hi, if_neg hj, h.notes, hM]
  have A := tabled_agree (a := a) (T := T) (κ := κ) (sid := (t.notes κ l).sid) (own := []) (pd := 0) names
    ["freshet/parcel", "freshet/digests", "freshet/ek", "freshet/header"]
  rw [eO] at e
  rw [show serves g κ l R t (.dealt _) c = takes g κ l R t _ c i.val (bytes front.val) (bytes pc.val) from rfl, takes]
  simp only [hi, if_neg hj]
  have U (O) := under_cases (κ := κ) (l := l) (R := R) (x := x) (front := front) (pc := pc) O (g := g) rfl hon hi
  by_cases op : Opens Y.O g x (j + 1) (bytes front.val) (bytes pc.val)
  swap
  · obtain ⟨-, tk⟩ := (U _).resolve_right fun c => op (opens_congr A ▸ c.1)
    obtain ⟨-, tk'⟩ := (U Y.O).resolve_right fun c => op c.1
    obtain ⟨e', rfl⟩ := Prod.mk.inj (e.trans (tk x.held))
    rw [show under _ _ _ _ _ _ _ = _ from tk' zh, if_neg fun ⟨c, v, hv, d⟩ => hv ((say_inj d).symm.trans c), below_pure]
    exact still h hg hl hp hz (fun _ => .rfl) rfl e' good'
  have gen := (closed_sound sound).2.1
  rw [hp, h.notes] at gen
  obtain ⟨y, hy, ne⟩ : ∃ y, x.take Y.O g i.val (bytes front.val) (bytes pc.val) = .ok y ∧ y.1 ≠ 1 := by
    rw [partyAt_some hi]
    rcases (take_cases Y.O rfl hon j _ _).resolve_left fun c => c.1 op with ⟨-, ⟨-, tk⟩ | ⟨u, -, tk⟩⟩ <;> exact ⟨_, tk x.held, nofun⟩
  obtain ⟨d, hd, d1, d2, d3, d4⟩ := gen j hj (partyAt_some hi) op.1 y (by rw [hy]; rfl) ne
  have turn : ∃ v ≠ 1, (under g κ l R Y.O (.dealt { x with held := zh }) c).2 = some (.ok ([[v]], none)) := by
    rcases (U Y.O).resolve_left fun c => c.1 op with ⟨-, ⟨-, tk⟩ | ⟨u, -, tk⟩⟩ <;> exact ⟨_, by decide, congrArg Prod.snd (tk zh)⟩
  obtain ⟨v1, len, plen, -, sealed, -⟩ := id op
  have fresh : (t.notes κ l).got j = none := Option.not_isSome_iff_eq_none.1 fun c => by
    have := (ver j).2 c; rw [show x.verdicts[j.val]! = 1 from v1] at this; cases this
  have ne : j ≠ l := fun c => by rw [c] at fresh; rw [fresh] at own; cases own
  obtain ⟨-, dealt, out, -⟩ := (facts h hg κ).links j l d hd
  simp only [frontStrings, List.cons.injEq, Prod.mk.injEq, List.append_cancel_left_eq, true_and, and_true] at d2
  obtain ⟨rec, dig⟩ := (facts h hg κ).passes j l hl ne d hd x.seeds[j.val]!
    (fun c => by rw [← d3, c, Shape.parcelLen] at plen; split at plen <;> simp at plen <;> omega) (d3 ▸ d4)
  rw [d2.1, d3] at rec
  rw [d2.2] at dig
  rw [show (t.notes κ j).links l = some d from hd, Option.elim_some] at hM
  rw [hM] at rec
  rw [sid] at d1
  obtain ⟨u, hu, tk⟩ := ((U (tabled a T κ (t.notes κ l).sid [] 0 M)).resolve_left fun c => c.1 (opens_congr A ▸ op)).2.resolve_left fun c =>
    c.1 _ (by rw [ses, ← d1]; exact rec)
  obtain rfl := Except.ok.inj (hu.symm.trans (by rw [ses, ← d1]; exact rec))
  obtain ⟨e', rfl⟩ := Prod.mk.inj (e.trans (tk x.held))
  rw [A.headerDig, sid] at e'
  have got : gotOf g T (fun j => DealOut.got (outOf T a.2 κ j)) κ l c = DealOut.got (outOf T a.2 κ j) := by
    simp only [c, gotOf, hi, Option.map_some, Option.getD_some, if_neg hj]
  rw [if_pos ⟨v1, turn⟩, below_bind, below_ask _ _ _ _ hl, act_take T a h.ok hj dealt (H.none j fresh).1, PMF.pure_bind, below_pure, out,
    show blind g { x with held := zh } j (bytes front.val) (bytes pc.val) = good { x with held := zh } j _ _ ⟨.replicate (Y.shape.low g) 0,
      .replicate (Y.shape.high g) 0, link Y.O d.sid (j + 1) (l + 1) d.secret, sieve Y.O d.sid (j + 1) (l + 1) d.secret⟩ by
        rw [← hs.low, ← hs.high, ← d4, d1]; unfold blind; rw [ses]; rfl]
  rw [Shape.frontLen] at len
  exact took h hg hl hp hz hi v1 m.sub e' good' sound got (held_took H rfl G ne rfl rfl dig sealed (show g.headerLen ≤ _ by omega)
    (d1 ▸ ⟨List.prefix_append .., List.prefix_append ..⟩) ⟨rfl, rfl⟩ (by rw [if_neg hj]; exact ⟨rfl, rfl, rfl, rfl, rfl, d, hd, d1, rfl, rfl⟩))
end Cases

end Take
open Take Frame in
theorem follows_take (i front pc) : Follows T a k (.ask κ l (.take i front pc)) := by
  refine follows_ask trivial fun s t m grp h hg hl _ => ?_
  intro g p z
  refine ⟨id, PMF.map_id _, fun R p' r good' e sound v hv => .inr ?_⟩
  have L : Lifts T a g κ l t m z p.read := lifts h hg κ hl
  by_cases c : ∀ x, p.read ≠ .dealt x
  · have c' (y) : z ≠ .dealt y := fun e => by
      rw [e] at L
      generalize p.read = x at L c
      cases x <;> first | exact L | exact c _ rfl
    obtain ⟨e', rfl⟩ := Prod.mk.inj (e.trans ((off (t := t) c).1 _))
    rw [(off c').2.1, below_pure] at hv
    have cl := closed_take (g := g) (T := T) (a := a) (s := s) (κ := κ) (l := l) (i := i) (front := front) (pc := pc) (R := R) (r := none)
      rfl e' (.inl rfl)
    exact quiet h hg hl (c := .take i front pc) trivial good' (by rw [cl]) (by rw [cl]; exact ⟨rfl, rfl, rfl⟩)
      (fun n got => by rw [e']; exact (off (κ := κ) (t := t) c).2.2 ..) (fun n got => (off (κ := κ) (t := t) c').2.2 ..) (e' ▸ L) rfl v hv
  obtain ⟨x, hp⟩ : ∃ x, p.read = .dealt x := by simpa using c
  obtain ⟨zh, hz⟩ : ∃ zh, z = .dealt { x with held := zh } := by
    rw [hp] at L
    generalize z = y at L
    cases y <;> first | exact ⟨_, congrArg _ L.1⟩ | exact L.elim
  have ses : x.session.group = g.mark := by rw [hp, hz] at L; rw [L.2.1]
  rw [hp] at e
  rw [hz] at hv
  cases hi : partyAt Y i.val with
  | some j => exact (Classical.em (j ∈ Y.C)).elim (corrupt h hg hl hp hz · hi good' e sound v hv) (honest h hg hl hp hz · hi good' e sound v hv)
  | none =>
    have no (O zh) : under g κ l R O (.dealt { x with held := zh }) (.take i front pc) =
        (.dealt { x with held := zh }, some (.error .Malformed)) := by
      rw [under_take, take_eq _ (by exact ses), if_pos (by exact partyAt_none hi)]; rfl
    obtain ⟨e', rfl⟩ := Prod.mk.inj (e.trans (no _ x.held))
    rw [show serves g κ l (id R) t (.dealt _) _ = takes g κ l R t _ _ i.val (bytes front.val) (bytes pc.val) from rfl, takes] at hv
    simp only [hi, no, below_pure] at hv
    exact still h hg hl hp hz (fun _ => .rfl) rfl e' good' v hv

end Refine.Freshet.Whole
