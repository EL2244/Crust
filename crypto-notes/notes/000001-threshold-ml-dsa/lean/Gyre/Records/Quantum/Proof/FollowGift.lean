import Gyre.Records.Quantum.Proof.FollowRelease
/-! # The release of a resharing in Follows

Game 3 notes the shares for honest newcomers, and reads the stream of each such gift less the share. So the parcel is the value of the
table, as under the simulator, and the late game keeps the vector. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β γ δ : Type}
variable {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
open Moving (place_tell place_show flat_slices)

/-- The same draws on both sides, with a property of their result. -/
theorem Cp.along {P : γ → δ → Prop} {Q : α → Prop} {c : Shut α} (h : Leaves Q c) {f : α → Shut γ} {f' : α → Shut δ}
    (hf : ∀ a, Q a → Cp P (f a) (f' a)) : Cp P (c >>= f) (c >>= f') := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact Cp.same (sample l) fun r => ih r (h r)
  | ask x => exact x.elim
section Values
variable {ν ν' : ℕ → Digest} {inlaid : Prop} {m m' : Mem p π} {bk : Book p.N π}
/-- At the hidden key of a link, the noted share and the stream of game 3 add up to the value of the table. -/
theorem rd_hidden {K ct} (h : secret z ct = some K) (hm : m'.gifts = 0) (s sid V i j) (k : Fin (5 * 256)) :
    m.gifts (sid, i) j ct k + nth (show Long from rd T z ν True m (.give K ct sid V i j)) k =
      nth (show Long from rd (cut T s) z ν' True m' (.give K ct sid V i j)) k := by
  have e (T : Table p π) (ν) (m : Mem p π) : rd T z ν True m (.give K ct sid V i j) =
      fun c : Fin (2 ^ 25) => (show Long from T (.inr (.inr (.inl (.give K ct sid V i j))))) c - nth (m.gifts (sid, i) j ct) c := by
    unfold rd look; simp only [true_or, true_and, h, if_true]; rfl
  have lt : k.val < 2 ^ 25 := k.isLt.trans (by norm_num)
  rw [e, e, hm]
  simp only [nth, lt, k.isLt, dif_pos, Pi.zero_apply, sub_zero, add_sub_cancel]; rfl
theorem walk_signGifts {i : Party p} (hi : i ∉ p.C) (d : Duty p π) (sid V w) (l : Log p π) : ∃ l', l ⊆ l' ∧ ∀ (β : Type) (f : Sent p π → Code p π β),
    walk T z ν inlaid m (signGifts enc i d sid V w >>= f) bk l =
      π.sig.sign (z.id i).2 (enc (.given, T.hash (.given d.task sid V (digestsV T d.next.com w)))) >>= fun σ =>
        walk T z ν inlaid m (f { parcels := w, digests := digestsV T d.next.com w, sigs := fun _ => σ })
          { bk with signed := (i, enc (.given, T.hash (.given d.task sid V (digestsV T d.next.com w)))) :: bk.signed } l' := by
  obtain ⟨l₁, a, e⟩ := (gives_digests (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := bk) d.next.com w).walk l
  refine ⟨(.given d.task sid V (digestsV T d.next.com w), T.hash (.given d.task sid V (digestsV T d.next.com w))) :: l₁,
    List.Subset.trans a.1.subset (List.subset_cons_self _ _), fun β f => ?_⟩
  unfold signGifts
  rw [LawfulMonad.bind_assoc, e, LawfulMonad.bind_assoc, walk_signOn enc hi]; rfl
theorem walk_served {c : Code p π α} (h : Served c) (f : α → Code p π β) (l) :
    walk T z ν inlaid m (c >>= f) bk l = serving z c bk >>= fun y => walk T z ν inlaid m (f y.1) y.2 l := by
  have := h.walk (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) bk l
  unfold walk at this ⊢; rw [serve_seq, this, bind_map_left]
theorem sent_member {x : Proc p π} (ok : x.duty.next.com.Ok) (w) {l} (hl : l ∈ x.duty.next.com.members) (ct) (k : Fin (5 * 256)) :
    sent z x w (num x.duty.next.com l) ct k = if l ∉ p.C ∧ Links z ct (x.duty.next.keys l) then (slice w l).getD k 0 else 0 :=
  congrFun (Moving.byNumber_num ok _ hl) k
/-- The parcels of game 3 and of the simulator are equal. -/
theorem wrapped_same {x : Proc p π} (a b c) {sid V links w} (s) (ok : x.duty.next.com.Ok) (hw : ∀ j : Party p, (slice w j).length = 1280)
    (hm : m.gifts (sid, x.num x.party) = sent z x w) (hm' : m'.gifts = 0)
    (hl : ∀ l e, links l = some e → l ∈ x.duty.next.com.members ∧ (l ∉ p.C → Links z e.1 (x.duty.next.keys l) ∧ secret z e.1 = some e.2)) :
    wrappedV (cut T s) z ν' True m' { x with s1 := a, mine := b, points := c } sid V links (fun l k => if l ∈ p.C ∩ x.duty.next.com.members then
      ((p.C ∩ x.duty.next.com.members).toList.flatMap (slice w)).getD (1280 * (p.C ∩ x.duty.next.com.members).toList.idxOf l + k.val) 0 else 0) =
    wrappedV T z ν True m x sid V links fun l k => (slice w l).getD k 0 := by
  funext l
  unfold wrappedV
  cases h : links l with
  | none => rfl
  | some e =>
    obtain ⟨mem, q⟩ := hl l e h
    refine congrArg some (Prod.ext rfl (funext fun k => ?_))
    dsimp only
    by_cases hC : l ∈ p.C
    · rw [if_pos (mem_inter.2 ⟨hC, mem⟩), flat_slices hw (mem_toList.2 (mem_inter.2 ⟨hC, mem⟩))]
      refine congrArg (fun y : Long => _ + nth y k) (rd_cut_give T z ν' ν True m' m s _ _ _ _ _ _ (funext fun k => ?_))
      erw [hm', hm, sent_member ok w mem, if_neg fun a => a.1 hC]; rfl
    · rw [if_neg fun a => hC (mem_inter.1 a).1, zero_add]
      refine (rd_hidden (m := m) (ν := ν) (q hC).2 hm' s sid V _ _ k).symm.trans ?_
      erw [hm, sent_member ok w mem, if_pos ⟨hC, (q hC).1⟩]; rfl
end Values

/-- The late game keeps one more vector. -/
theorem Rel.hand (R : Rel T z ω u v) {g} (h : Handed z u.1 g) : Rel T z ω u (v.1, { v.2 with gifts := v.2.gifts ++ [g] }) :=
  { R with
    procs := fun n x hx => let ⟨y, hy, tw⟩ := R.procs n x hx
      ⟨y, hy, tw.grow (List.prefix_refl _) (List.prefix_append _ _) (List.Subset.refl _)⟩
    gifts := fun a ha => (List.mem_append.1 ha).elim (R.gifts a) fun e => List.mem_singleton.1 e ▸ h }
variable [Inhabited π.kem.EK]
/-- Game 3 notes the shares of a process that has sent nothing yet. -/
theorem Rel.note (R : Rel T z ω u v) (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) (hν : Function.Injective ω.2) (hc : ¬ Clash u.2)
    {x b} (hx : x ∈ u.1.state.procs) (hb : x.batch = some b) (ht : ¬ Told x) (w) :
    Rel T z ω ({ u.1 with gifts := Function.update u.1.gifts (b.sid, x.num x.party) w }, u.2) v :=
  { R with
    pads := fun n x y a b c d V e i hi hc => (R.pads n x y a b c d V e i hi hc).trans (padKey_congr ..)
    gifts := fun g hg => by
      obtain ⟨x', d, j, t, e⟩ := R.gifts g hg
      refine ⟨x', d, j, t, (Function.update_of_ne (fun q => ht ?_) _ _).trans e⟩
      obtain ⟨q₁, q₂⟩ := Prod.mk.inj q
      cases S.dealerAt_eq (apart_of hν) hc (a := (b.sid, x.num x.party)) ⟨⟨d.1, rfl, q₁ ▸ d.2.2⟩, q₂⟩ ⟨⟨hx, rfl, by rw [hb]; rfl⟩, rfl⟩
      exact t }
/-- The simulator's release of a resharing, once the late game has answered. -/
theorem sim_gift {m : Mem p π} {n : ℕ} {x b V} {t : Late.State (kinds p π)} (hp : m.state.procs[n]? = some x) (hb : x.batch = some b)
    (hh : x.halted = false) (hs : x.seen = some V) {a cs} (hj : x.duty.job = .reshare a cs) (hk : ∃ v k, (place Γ H E x).1 = .tell v k) :
    sim T z ω mat Γ H E (mimic z enc mat Γ H E (.release n) m) t = serving z (reach m.state.seeds x) m.book >>= fun r =>
      r.1.elim (pure (({}, { m with book := r.2 }), t)) fun links => sim T z ω mat Γ H E (do
        let o ← ideal (.release n)
        let ((y, s), book) ← run z { m with book := r.2 } do
          let y ← sharing (place Γ H E x).2 (opens (x.plan Γ H E b V) V.rest) b.sid V.V []
          let w ← wrapped x b.sid V.V links fun l k => if l ∈ p.C ∩ x.duty.next.com.members then
            o.1.getD (1280 * (p.C ∩ x.duty.next.com.members).toList.idxOf l + k.val) 0 else 0
          (y, ·) <$> signGifts enc x.party x.duty b.sid V.V w
        pure (s, { m with book, state := { m.state with procs := m.state.procs.set n { x with
          said := y :: x.said, seen := (o.2.bind (·.1.seen)).map fun W => ⟨W.D, W.rest, W.V⟩ } } })) t := by
  obtain ⟨w, k, hk⟩ := hk
  simp only [mimic, Move.proc, hp, hb, hh, hs, hk, hj, and_self, if_true]
  rw [sim_bind, sim_run T z ω mat Γ H E m _ _ t [], (served_reach _ _).walk, Functor.map_map, bind_map_left]
  congr 1; funext r
  obtain ⟨_ | links, bk⟩ := r
  · rfl
  · obtain ⟨⟩ := x; simp only at hh hb; subst hh hb; rfl
theorem release_gift (G : Γ.Good) (hz : Apart z) (hν : Function.Injective ω.2) (hc : ¬ Clash u.2)
    (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) (R : Rel T z ω u v) {n : ℕ}
    {x b V} (hx : u.1.state.procs[n]? = some x) (hb : x.batch = some b) (hh : x.halted = false) (hs : x.seen = some V)
    {a₀ cs} (hj : x.duty.job = .reshare a₀ cs) {w k} (hk : (place Γ H E x).1 = .tell w k) : Goes T z ω enc mat Γ H E (.release n) u v := by
  obtain ⟨a, bb, cc, y, W, -, -, -, -, hx', hy, tw, hys, eW, hpl, hyb⟩ := R.acts Γ H E hx hb hh hs
  subst eW
  have hxm := List.mem_of_getElem? hx
  have F := S.procs n x hx
  obtain ⟨hrest, hlock, hlen⟩ := place_tell hj hs hk
  have hn : n < v.2.procs.length := (List.getElem?_eq_some_iff.1 hy).1
  have nt : ¬ Told x := fun ⟨_, e, q⟩ => by cases hs.symm.trans e; rw [hrest] at q; simp at q
  have ok : x.duty.next.com.Ok := by
    have := F.task.job; rw [hj] at this; obtain ⟨⟨_, _, -, q⟩, -⟩ := this; exact q.ok
  have en : noted z Γ H E u.1 (.release n) = { u.1 with gifts := Function.update u.1.gifts (b.sid, x.num x.party) (sent z x w) } := by
    simp only [noted, hx, hk, hj, hb]; rfl
  have R₁ := R.note S hν hc hxm hb nt (sent z x w)
  have seeds : v.1.state.seeds = u.1.state.seeds := by rw [R.state]
  unfold Goes
  rw [moveAt_noted _ trivial, en, drive_gift enc mat Γ H E z.public hx hb hh hs hk hj,
    sim_gift hx' hb hh hs hj (tell_shape (place_shadow G H E x a bb cc).2.symm hk), seeds, R.book]
  generalize hm : ({ u.1 with gifts := Function.update u.1.gifts (b.sid, x.num x.party) (sent z x w) } : Mem p π) = m₁
  obtain ⟨l₁, a₁, e₁⟩ := (gives_sharing (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := m₁) (b := u.1.book) (place Γ H E x).2
    (opens (x.plan Γ H E b ⟨W.D, W.rest, W.V⟩) W.rest) b.sid W.V []).walk u.2
  rw [e₁, walk_served (served_reach _ _), _root_.map_bind]
  refine Cp.along (leaves_reach u.1.state.seeds x u.1.book) ?_
  rintro ⟨_ | links, bk⟩ ⟨-, hl⟩
  · subst hm; exact Cp.pure fun _ => ⟨rfl, R₁.flags a₁.1.subset⟩
  replace hl := hl links rfl
  dsimp only [Option.elim] at hl ⊢
  obtain ⟨ll, q⟩ := lq_release_gift (T := T) (z := z) mat Γ H E ω hy hyb (tw.halted.trans hh) hys (hpl ▸ hk) (hpl ▸ hlock)
    (c := (x.duty.who, some x.duty.next, cs)) (a := a₀) (by rw [tw.job, job', hj]) v.2.log
  rw [sim_bind, sim_ideal, q, map_pure, pure_bind, sim_bind, sim_run T z ω mat Γ H E _ _ _ _ []]
  simp only [face, Late.Move.proc, List.getElem?_set_self hn]
  generalize ht : ({ v.2 with
    procs := v.2.procs.set n (lwent T (lsaying T y W []) W .told), first := lfirsts Γ H E v.2 y b.sid W 0
    gifts := v.2.gifts ++ [((y.party, b.sid, W.V), w)], log := ll } : Late.State (kinds p π)) = t
  have hg : m₁.gifts (b.sid, x.num x.party) = sent z x w := by subst hm; exact Function.update_self ..
  have ew := wrapped_same (T := T) (ν := nth ω.2) (ν' := 0) (m := m₁) (m' := { v.1 with book := bk }) a bb cc (sid := b.sid) (V := W.V) (links := links) t ok hlen
    hg R.blank fun l e h => by
      have := (hl l).2
      rw [h] at this
      split at this
      · rename_i mem
        refine ⟨mem, fun hC => ?_⟩
        obtain ⟨u', _, -, drawn⟩ := F.newcomers a₀ hj l mem hC
        obtain ⟨s, hs, ks⟩ := S.entry drawn
        rw [S.link_slot hz hs (.inr rfl)] at this
        obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 this.symm
        exact ⟨⟨_, s, ks, rfl⟩, secret_link hz ..⟩
      · cases this
  obtain ⟨l₂, a₂, e₂⟩ := (gives_wrapped (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := m₁) (b := bk) x b.sid W.V links
    fun l k => (slice w l).getD k 0).walk l₁
  obtain ⟨l₃, a₃, e₃⟩ := (Gives.hash (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := m₁) (b := bk) (.next W.V .told)).walk l₂
  obtain ⟨l₄, s₄, e₄⟩ := walk_signGifts (enc := enc) (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := m₁) (bk := bk) F.honest.1 x.duty b.sid W.V
    (wrappedV T z (nth ω.2) True m₁ x b.sid W.V links fun l k => (slice w l).getD k 0) l₃
  obtain ⟨l₅, -, e₅⟩ := (gives_sharing (T := cut T t) (z := z) (ν := 0) (inlaid := True) (m := { v.1 with book := bk }) (b := bk)
    (place Γ H E { x with s1 := a, mine := bb, points := cc }).2
    (opens (({ x with s1 := a, mine := bb, points := cc } : Proc p π).plan Γ H E b ⟨W.D, W.rest, W.V⟩) W.rest) b.sid W.V []).walk []
  obtain ⟨l₆, -, e₆⟩ := (gives_wrapped (T := cut T t) (z := z) (ν := 0) (inlaid := True) (m := { v.1 with book := bk }) (b := bk)
    { x with s1 := a, mine := bb, points := cc } b.sid W.V links fun l k => if l ∈ p.C ∩ x.duty.next.com.members then
      ((p.C ∩ x.duty.next.com.members).toList.flatMap (slice w)).getD (1280 * (p.C ∩ x.duty.next.com.members).toList.idxOf l + k.val) 0 else 0).walk l₅
  obtain ⟨l₇, -, e₇⟩ := walk_signGifts (enc := enc) (T := cut T t) (z := z) (ν := 0) (inlaid := True) (m := { v.1 with book := bk }) (bk := bk)
    F.honest.1 x.duty b.sid W.V (wrappedV T z (nth ω.2) True m₁ x b.sid W.V links fun l k => (slice w l).getD k 0) l₆
  rw [e₂, e₃, e₄]
  erw [e₅, e₆, ew, map_eq_pure_bind _ (signGifts ..), e₇]
  rw [(place_shadow G H E x a bb cc).1, opens_shadow H E G x a bb cc]
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, walk_pure, map_pure, pure_bind, sim_pure]
  refine Cp.same _ fun σ => Cp.pure fun _ => ⟨rfl, ?_⟩
  subst hm ht
  have sub : l₁ ⊆ l₄ := List.Subset.trans (a₂.1.trans a₃.1).subset s₄
  have K := R₁.mark Γ H E hx hy hb (Moving.same_job S hc hxm hb) (V := ⟨W.D, W.rest, W.V⟩) rfl 0
  obtain ⟨y', hy', tw'⟩ := K.procs n x hx
  cases hy.symm.trans hy'
  have A := K.advance (x₁ := went T x ⟨W.D, W.rest, W.V⟩ .told) hx hx' hy (List.Subset.trans a₁.1.subset sub) rfl rfl rfl rfl (told_went hs _)
    (twins_went tw' (List.Subset.trans a₁.1.subset sub) hs hys .told _ ll)
    (fun b' hb' V' hV' => by cases hV'; exact K.pads n x y hx hy b' hb' ⟨W.D, W.rest, W.V⟩ hs) fun V' hV' msg hm => by
      cases hV'; exact R.backed x hxm ⟨W.D, W.rest, W.V⟩ hs msg (by simpa using hm)
  have ln := (List.getElem?_eq_some_iff.1 hx).1
  have hx₁ := List.getElem?_set_self (a := went T x ⟨W.D, W.rest, W.V⟩ .told) ln
  have hy₁ := List.getElem?_set_self (a := lwent T y W .told) hn
  have B := A.hand (g := ((y.party, b.sid, W.V), w)) ⟨_, ⟨List.mem_of_getElem? hx₁, tw.party.symm, by show x.batch.map _ = _; rw [hb]; rfl⟩,
    ⟨a₀, cs, hj⟩, ⟨_, rfl, by simp⟩, hg⟩
  obtain ⟨y', hy', tw₁⟩ := B.procs n _ hx₁
  cases hy₁.symm.trans hy'
  have C := B.advance (x₁ := saying (went T x ⟨W.D, W.rest, W.V⟩ .told) (T.hash (shareNode Γ H E T x b ⟨W.D, W.rest, W.V⟩ []))) hx₁
    (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx').1) hy₁ (List.Subset.refl _) rfl rfl rfl rfl id
    (twins_saying (W := W) tw₁ (List.Subset.refl _) hb (List.prefix_append _ _) (sub (a₁.2.1 _ (.inr rfl))) (sub (a₁.2.1 _ (.inl rfl)))
      (fun _ _ => by
        simp only [Late.State.gift, Option.isSome_map, List.find?_isSome]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp [tw.party, went]⟩) _ ll)
    (B.pads n (went T x ⟨W.D, W.rest, W.V⟩ .told) (lwent T y W .told) hx₁ hy₁)
    (B.backed (went T x ⟨W.D, W.rest, W.V⟩ .told) (List.mem_of_getElem? hx₁))
  have D := C.flags (bk := { bk with signed := (x.party, enc (.given, T.hash (.given x.duty.task b.sid W.V (digestsV T x.duty.next.com
    (wrappedV T z (nth ω.2) True { u.1 with gifts := Function.update u.1.gifts (b.sid, x.num x.party) (sent z x w) } x b.sid W.V links
      fun l k => (slice w l).getD k 0))))) :: bk.signed }) (l₂ := ll) (List.Subset.refl _)
  simp only [List.set_set] at D
  exact D
theorem step_release : Step.Release := by
  intro p π _ T z ω enc mat Γ G H E hF hz hν n u v hc ht S R
  refine mirrors_of T z ω enc mat Γ H E (.release n) hc ht ?_
  by_cases act : ∃ x b V, u.1.state.procs[n]? = some x ∧ x.batch = some b ∧ x.halted = false ∧ x.seen = some V ∧
    ((∃ v note k, (place Γ H E x).1 = .show v note k) ∨ ∃ v k, (place Γ H E x).1 = .tell v k)
  · obtain ⟨x, b, V, hx, hb, hh, hs, hk⟩ := act
    by_cases hj : ∃ a cs, x.duty.job = .reshare a cs
    · obtain ⟨a, cs, hj⟩ := hj
      rcases hk with ⟨_, _, _, hk⟩ | ⟨_, _, hk⟩
      exacts [(place_show hk a hj).elim, release_gift G hz hν hc S R hx hb hh hs hj hk]
    · exact release_plain G hc S R hx hb hh hs (fun a cs e => hj ⟨a, cs, e⟩) hk
  obtain ⟨l₁, e₁, s₁, -⟩ := gives_release_idle (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := noted z Γ H E u.1 (.release n))
    (bk := u.1.book) enc mat Γ H E z.public (n := n) (s := u.1.state) (fun x b V h₁ h₂ h₃ h₄ h₅ => act ⟨x, b, V, h₁, h₂, h₃, h₄, h₅⟩) u.2
  rw [moveAt_noted _ trivial, e₁, sim_release_idle enc mat Γ H E v.2 fun x' b V h₁ h₂ h₃ h₄ h₅ => ?_]
  · refine Cp.pure fun _ => ⟨rfl, Rel.mono_log s₁.subset ?_⟩
    simp only [noted]
    split; swap; · exact R
    split; swap; · exact R
    rename_i x hx _ _ _ w k a cs b hk hj hb
    cases hs : x.seen with
    | none => simp only [place, hs] at hk; cases hk
    | some V =>
      refine R.note S hν hc (List.mem_of_getElem? hx) hb (fun ⟨_, e, q⟩ => ?_) _
      cases hs.symm.trans e; rw [(place_tell hj hs hk).1] at q; simp at q
  obtain ⟨x, hx⟩ : ∃ x, u.1.state.procs[n]? = some x :=
    ⟨_, List.getElem?_eq_getElem (R.shadows.length_eq ▸ (List.getElem?_eq_some_iff.1 h₁).1)⟩
  obtain ⟨a, bb, cc, hx'⟩ := R.shadow hx
  cases h₁.symm.trans hx'
  have sh := (place_shadow G H E x a bb cc).2
  exact act ⟨x, b, V, hx, h₂, h₃, h₄, h₅.imp (fun ⟨_, _, _, e⟩ => let ⟨_, _, e', _⟩ := show_shape sh e; ⟨_, _, _, e'⟩) fun ⟨_, _, e⟩ => tell_shape sh e⟩
end Gyre.Records.Typed.Lifted
