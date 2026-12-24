import Glaze.Game.Proof.Keys.NamesInv
/-! # Names: a reply keeps the invariant -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.PoolNames
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game.OnWire (limits desk)
open Glaze.Game.OnKeys (Last last Tight Valid Responds Before)
open Glaze.Game (OnKeys.Ends OnKeys.Shaped)
variable {G : Setup} {F : Face G} {Φ : Suite G} {s : Crs G} {ρ : Rules G}
  {N : ℕ → Option (Nonces G)} {L : ℕ → List ℕ} {l : List (Moulin.Engine.Run G)} {z z' : Tosses.State Φ.plan} {b : Notice G} {a a' : Moulin.Engine.Run G} {c : ℕ}

theorem view_three (d : Digest G) : view .three d = d := if_neg nofun
/-- What the channel code hears: the tosses stay calm, and toss 3 gives its settled value on openings that the table holds. -/
theorem wp_hear (i d r sum tags e) (u : Base Φ) (p : Pending u.2) : Wp (lowly s ρ) (hear (F := F) i d r sum tags e) u fun y u' =>
    u'.1 = u.1 ∧ Calm (fun _ => False) (fun _ => False) u.2 u'.2 ∧ ∀ v ∈ y, e = some .three → i ∈ d.1.old →
      (∀ w, u'.2.done (nameOf d, .three) = some (d, w) → v.1 = w) ∧
      ∀ j ∈ Φ.plan.who (nameOf d, .three), ∃ pad, u'.2.com ((nameOf d, .three), j, opens r j) = some ((Φ.plan.list (nameOf d, .three) d j).1, pad) := by
  rcases e with _ | e
  · exact ⟨rfl, .refl p, fun _ _ => nofun⟩
  refine .bind ((wp_tested ..).mono ?_)
  rintro ok _ rfl
  refine iteInduction (motive := fun q => Wp _ q _ _) (fun _ => ?_) fun _ => ⟨rfl, .refl p, nofun⟩
  have tail {v} {u' : Base Φ} {E : Option (Value G × Moulin.Engine.Dealt) → Base Φ → Prop} (h : ∀ y, E (some (v, y)) u') :
      Wp (lowly s ρ) (if e = .one ∧ i ∈ d.1.new then prim (F := F) (.receive (nameOf d) i sum) >>= fun y => pure (some (v, y))
        else pure 0 >>= fun y => pure (some (v, y))) u' E := by
    split_ifs
    · rintro y _ rfl; exact h y
    · exact h _
  refine iteInduction (motive := fun q => Wp _ q _ _) (fun _ => .bind (wp_toss.mono ?_)) fun c => tail fun y => ⟨rfl, .refl p, fun _ _ _ o => absurd (.inr o) c⟩
  rintro (_ | v) u' ⟨e1, h⟩
  · exact ⟨e1, (calm_read p h).1, nofun⟩
  refine tail fun y => ⟨e1, (calm_read p h).1, ?_⟩
  rintro _ ⟨⟩ ⟨⟩ -
  rw [view_three] at h
  exact ⟨fun w e => (Tosses.mem_reading h).2 w ((Tosses.mem_reading h).1.2.2 ▸ e) v rfl, (calm_read (ex := fun _ => False) (cm := fun _ => False) p h).2 rfl⟩
/-- What goes with a message: at most one opening, of the echo that it carries. -/
theorem wp_emit (i d) (m : Said G) (u : Base Φ) (p : Pending u.2) : Wp (lowly s ρ) (emit (F := F) i d m) u fun y u' =>
    u'.1 = u.1 ∧ Calm (fun x => ∃ e ∈ m.echo, x = ((nameOf d, e), i)) (fun _ => False) u.2 u'.2 ∧ (m.echo = some .three → i ∈ d.1.old →
      ∀ c, u.2.vowed ((nameOf d, .three), i) = some (c, none) → Φ.plan.late (nameOf d, .three) = {i} → c = Φ.plan.list (nameOf d, .three) d i →
        ∃ v o, Settled u'.2 (nameOf d, .three) i d v o ∧ y.listed = [o.val]) := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · exact ⟨rfl, .refl p, nofun⟩
  have tail (x : List ℕ) {u' : Base Φ} {E : Message Φ → Base Φ → Prop} (h : ∀ t y, E ⟨body, x, t, y⟩ u') : Wp (lowly s ρ)
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (F := F) (.tag e i j d x)) >>= fun t =>
        if e = .one ∧ i ∈ d.1.old then ((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= fun y =>
          pure ⟨body, x, t, y⟩ else pure [] >>= fun y => pure ⟨body, x, t, y⟩) u' E := by
    refine .bind ((wp_still (fun _ _ _ _ c => c) _ _).mono ?_)
    rintro t _ rfl
    split_ifs
    · refine .bind ((wp_still (fun _ _ _ _ c => c) _ _).mono ?_)
      rintro y _ rfl; exact h t y
    · exact h _ _
  refine iteInduction (motive := fun q => Wp _ q _ _) (fun _ => .bind (.map (wp_toss.mono ?_))) fun c => tail _ fun _ _ => ⟨rfl, .refl p, ?_⟩
  · rintro o u' ⟨e1, h⟩
    have k := calm_reveal (cm := fun _ => False) p h
    refine tail _ fun _ _ => ⟨e1, k.1.mono (fun x c => ⟨e, rfl, c⟩) fun _ => id, ?_⟩
    rintro ⟨⟩ - c v late lst
    rw [view_three] at k
    obtain ⟨h1, w, h2⟩ := k.2 c v late lst
    exact ⟨w, o, ⟨⟨c, h1⟩, h2⟩, rfl⟩
  · rintro ⟨⟩ o
    exact absurd ⟨nofun, o⟩ c
theorem fill_batch {t : Moulin.Engine.Task G} (h : t.to = none) (r : Common G) : Φ.fill t r = r := by
  obtain ⟨_ | _ | _⟩ := t
  · cases h
  · rfl
  · cases h
theorem nameOf_cons {t : Moulin.Engine.Task G} {r : Common G} {l} (h : l ≠ []) : nameOf (t, r :: l) = nameOf (t, l) := by
  obtain _ | ⟨x, l⟩ := l
  exacts [absurd rfl h, by simp [nameOf]]
/-- Run `c` moves on, with the new view `d`. -/
theorem Inv.moved {ex L' b'} (hG : G.Ok) (I : Inv s ρ N L l z b) (e : l[c]? = some a) (h : Calm ex (fun _ => False) z z') {ns} (n : N c = some ns)
    (hx : ∀ x, ex x → x.1.1 = (a.dg.1, ns) ∧ x.2 = a.party) (pa : a'.party = a.party) (t : a'.dg.1 = a.dg.1) (nm : nameOf a'.dg = (a.dg.1, ns))
    (hL : ∀ c' ≠ c, L' c' = L c') (hb : b'.2 = b.2 ∧ b'.1.length = b.1.length ∧ ∀ c' ≠ c, b'.1[c']? = b.1[c']?)
    (view : ∃ d, b'.1[c]? = some (a.party, d) ∧ (a.Leads → a'.wait.isSome ∨ a'.kept.isSome → d = a'.dg)) (st : a.Leads → Stand s z' (N c) (L' c) a') :
    Inv s ρ N L' (l.set c a') z' b' := by
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have R := I.runs c a e
  have lead : a'.Leads ↔ a.Leads := by simp only [Moulin.Engine.Run.Leads, pa, t]
  refine ⟨fun c' y e' => ?_, by rw [hb.2.1, I.len, List.length_set], by rw [List.length_set]; exact I.cap,
    fun c' le => I.fresh c' (by rwa [List.length_set] at le), h.pending, fun t' ns' x i v => ?_⟩
  · by_cases k : c' = c
    · subst k
      rw [List.getElem?_set_self lt] at e'; cases e'
      exact ⟨t ▸ R.ok, t ▸ R.batch, fun _ => ⟨ns, n, t ▸ nm⟩, fun y w => pa ▸ hb.1 ▸ R.nonce y w, let ⟨d, v1, v2⟩ := view; ⟨d, pa ▸ v1, fun w => v2 (lead.1 w)⟩, fun w => st (lead.1 w)⟩
    · rw [List.getElem?_set_ne (Ne.symm k)] at e'
      have R' := I.runs c' y e'
      refine ⟨R'.ok, R'.batch, R'.named, hb.1 ▸ R'.nonce, hb.2.2 c' k ▸ R'.view, fun w => hL c' k ▸ (R'.stand w).calm hG R'.ok w h fun ns' n' x => k ?_⟩
      obtain ⟨h1, h2⟩ := hx _ x
      cases (Prod.mk.inj h1).2
      exact Sum.inl.inj ((R'.nonce _ n').1.symm.trans ((show y.party = a.party from h2) ▸ (R.nonce _ n).1))
  · obtain ⟨c', y, e', h1, h2, h3⟩ := I.vowed t' ns' x i ((h.new _ v).resolve_right id)
    by_cases k : c' = c
    · subst k; cases e.symm.trans e'
      exact ⟨c', a', List.getElem?_set_self lt, pa.trans h1, t.trans h2, h3⟩
    · exact ⟨c', y, (List.getElem?_set_ne (Ne.symm k)).trans e', h1, h2, h3⟩
theorem tight_cut {t : Moulin.Engine.Task G} {l γ rk ck} (h : Tight s t l γ rk ck) : Tight s t l γ (fun j e => if j ∈ t.old then rk j e else 0) ck := by
  refine ⟨fun j hj e => ?_, h.2⟩
  simpa only [Scene.err, Scene.map, Scene.plain, if_pos hj] using h.1 j hj e
/-- What the code of a first honest party comes to on the reply `r`, if toss 3 gives the challenge of `v`. -/
def Comes (s : Crs G) (a : Moulin.Engine.Run G) (r : Common G) (v : Value G) (y : Next G) : Prop :=
  (∀ e k, a.wait = some (e, k) → (∀ g : Got G, Before s a.dg.1 (g.body :: bodies a.dg.2) (k g).run) → AfterBefore s a.dg.1 (r.body :: bodies a.dg.2) y) ∧
  (∀ k, a.wait = some (some .three, k) → (∀ g : Got G, Responds s a.dg.1 (bodies a.dg.2) (challenge g.coin.2.2) (k g).run) → a.party ∈ a.dg.1.old →
    AfterResponds s a.dg.1 (bodies a.dg.2) (challenge v.1.1.2.2) y) ∧
  ∀ e k (ok : Body G → Prop), a.wait = some (e, k) → (∀ g : Got G, OnKeys.Ends (ok g.body) (k g).run) → ∃ o, y = .inl o ∧ (o.isSome → ok r.body)
theorem all_and {β : Type} {P E : β → Prop} {p : Mid F β} (h : All P p) (h' : All E p) : All (fun a => P a ∧ E a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | coin n k ih => exact fun i => ih i (h i) (h' i)
  | ask x k ih => exact fun i => ih i (h i) (h' i)
theorem all_forall {ι : Sort _} {β : Type} {P : ι → β → Prop} {p : Mid F β} (h : ∀ i, All (P i) p) : All (fun a => ∀ i, P i a) p := by
  induction p with
  | ret a => exact h
  | coin n k ih => exact fun j => ih j fun i => h i j
  | ask x k ih => exact fun j => ih j fun i => h i j
theorem all_comes {e k r v} (w : a.wait = some (e, k)) (g : Got G) (h1 : g.body = r.body) (h2 : g.coin = coinOf a e v.1) (x : Bool) :
    All (F := F) (Comes s a r v) (advance x (k g).run) := by
  refine all_and (all_forall fun e' => all_forall fun k' => all_forall fun w' => all_forall fun h => ?_) (all_and
    (all_forall fun k' => all_forall fun w' => all_forall fun h => all_forall fun o => ?_)
    (all_forall fun e' => all_forall fun k' => all_forall fun ok => all_forall fun w' => all_forall fun h => ?_)) <;> cases w.symm.trans w'
  · exact h1 ▸ all_before (h g) x
  · have : g.coin = v.1.1 := h2.trans (if_pos ⟨o, by simp⟩)
    exact this ▸ all_responds (h g) x
  · exact h1 ▸ all_ends (h g) x
theorem card_old (hG : G.Ok) {t : Moulin.Engine.Task G} (ok : t.Ok) : #t.old ≤ 128 := by
  obtain ⟨_ | _ | _⟩ := t
  exacts [card_on hG _, (card_le_card ok.2.1).trans (card_on hG _), (card_le_card ok.2.1).trans (card_on hG _)]
/-- Where the run stands after its next message. -/
theorem Stand.next (hG : G.Ok) {ns r v y lst lst'} {m : Said G} (ok : a.dg.1.Ok) (lead : a.Leads) (w : a.wait.isSome) (st : Stand s z (some ns) lst a)
    (nm : a.dg.2 ≠ [] → nameOf a.dg = (a.dg.1, ns)) (nm' : nameOf a'.dg = (a.dg.1, ns)) (aux : r.aux a.party = lst)
    (heard : a.wait.bind (·.1) = some .three → (∀ w, z.done (nameOf a.dg, .three) = some (a.dg, w) → v = w) ∧ ∀ j ∈ Φ.plan.who (nameOf a.dg, .three),
      ∃ pad, z.com ((nameOf a.dg, .three), j, opens r j) = some ((Φ.plan.list (nameOf a.dg, .three) a.dg j).1, pad))
    (pa : a'.party = a.party) (dg : a'.dg = (a.dg.1, r :: a.dg.2)) (comes : Comes s a r v y) (went : Went a a' (some m) y)
    (calm : Calm (fun x => ∃ e ∈ m.echo, x = ((nameOf a'.dg, e), a.party)) (fun _ => False) z z')
    (shown : m.echo = some .three → ∀ c, z.vowed ((nameOf a'.dg, .three), a.party) = some (c, none) → Φ.plan.late (nameOf a'.dg, .three) = {a.party} →
      c = Φ.plan.list (nameOf a'.dg, .three) a'.dg a.party → ∃ v o, Settled z' (nameOf a'.dg, .three) a.party a'.dg v o ∧ lst' = [o.val]) :
    Stand s z' (some ns) lst' a' := by
  have old : a.party ∈ a.dg.1.old := (mem_sdiff.1 (head_mem lead)).1
  have late := late_third (Φ := Φ) hG ok lead ns
  have t : a'.dg.1 = a.dg.1 := by rw [dg]
  have t2 : a'.dg.2 = r :: a.dg.2 := by rw [dg]
  have keep (e : m.echo ≠ some .three) {x} (h : z.vowed (third Φ a.dg.1 ns, a.party) = some x) :=
    calm.stable _ _ late (by rw [h]; nofun) fun ⟨_, h1, h2⟩ => absurd (by rw [h1]; exact congrArg (some ·.1.2) h2.symm) e
  rcases st with ⟨e, k, h1, h2, -, -, h5, h6⟩ | ⟨k, _, v₀, o, h1, h2, ⟨⟩, h4, h5, ⟨⟨c, h6⟩, h7⟩, h8⟩ |
    ⟨k, _, v₀, r₀, l, h1, h2, ⟨⟩, h4, h5, h6, ⟨⟨c, h7⟩, h8⟩, h9⟩ | ⟨h1, -⟩
  · have cm := comes.1 e k h1 h5
    obtain ⟨c, h7, h8⟩ := h6 ns rfl
    have ent (x) : Φ.entry (a'.dg.2.getLast?.elim x (·.aux a.party)) .three = c := by
      rw [← h8, t2]
      rcases a.dg.2 with _ | ⟨x, l⟩
      · exact congrArg (Φ.entry · .three) aux
      · rw [List.getLast?_cons_cons]; cases e : (x :: l).getLast? <;> simp at e ⊢
    rcases y with o | ⟨m', k'⟩
    · cases cm.1; cases went.2.2
    obtain ⟨g1, g2, g3⟩ := went
    have g3 : m.echo = m'.echo.filter (a.party ∈ ·.senders a.dg.1) := Option.some.inj g3
    rcases cm with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · refine .early _ _ g1 (g2.trans h2) c1 c2 (by rw [t, t2]; exact c3) ?_
      rintro _ ⟨⟩
      rw [t, pa]
      exact ⟨c, (keep (fun e => c1 (Option.eq_some_of_filter_eq_some (g3.symm.trans e))) h7).1.trans h7, ent _⟩
    · dsimp only at c1
      rw [c1] at g1 g3
      obtain ⟨v, o, s1, s2⟩ := shown (g3.trans (by simp [Option.filter, Echo.senders, old])) c (nm' ▸ h7) (nm' ▸ late) (ent []).symm
      exact .shown _ ns v o g1 (g2.trans h2) rfl (by simp [t2]) (by rw [t, t2]; exact c3) (by rw [t, pa]; rw [nm'] at s1; exact s1) s2
  · obtain ⟨e1, e2⟩ := heard (by rw [h1]; rfl)
    rw [nm h4] at e1 e2
    obtain rfl := e1 _ h7
    have cm := comes.2.1 k h1 h5 old
    rcases y with o | ⟨m', k'⟩
    · cases cm; cases went.2.2
    obtain ⟨g1, g2, g3⟩ := went
    have c1 : m'.echo = none := cm.1
    rw [c1] at g1 g3
    have k := keep (by rw [show m.echo = none from Option.some.inj g3]; nofun) h6
    refine .heard _ ns v r a.dg.2 g1 (g2.trans h2) rfl t2 h4 (by rw [t]; exact cm.2) ?_ fun j hj => ?_
    · rw [t, pa, show opens r a.party = o by simp [opens, aux, h8]]
      exact ⟨⟨c, k.1.trans h6⟩, k.2.1.trans h7⟩
    · rw [t] at hj ⊢
      obtain ⟨pad, e⟩ := e2 j ((who_third hG ok ns).symm ▸ hj)
      exact ⟨pad, fun _ => k.2.2 _ _ _ e⟩
  · obtain ⟨_ | o, rfl, fit⟩ := comes.2.2 _ k (fun b => Tight s a.dg.1 (bodies l) (challenge v₀.1.1.2.2) (fun j e => b.ring (.z (.rk j e))) (b.ring (.z .ck))) h1 h6
    · cases went.2.2
    have n : nameOf (a.dg.1, l) = (a.dg.1, ns) := (nameOf_cons (r := r₀) h5).symm.trans (by rw [← h4]; exact nm (by simp [h4]))
    refine .over went.1 fun _ => ?_
    rw [dg, h4] at nm' ⊢
    refine ⟨calm.valid ⟨a.party, c, v₀, ?_⟩, n.trans nm'.symm, nofun⟩
    simp only [last, step, n, if_pos old]
    refine ⟨late, h7, h8, ⟨tight_cut (fit rfl), fun j hj => ⟨if_neg hj, funext fun _ => if_neg hj⟩, card_old hG ok⟩, fun j hj ne => ?_⟩
    replace hj : j ∈ a.dg.1.old := (who_third (Φ := Φ) hG ok ns).subset hj
    obtain ⟨pad, e⟩ := h9 j hj
    exact ⟨pad, by rw [if_pos hj]; exact e ne⟩
  · simp [h1] at w
theorem done_set {P P' : Parties G} (I : Inv s ρ N L P.runs z b) (e : P.runs[c]? = some a) (w : a.wait.isSome) (h : P'.runs = P.runs.set c a')
    (p : P'.passed = P.passed) (c' y) (d : Done P c' y) : Done P' c' y := by
  obtain ⟨d1, x, d2, d3, d4, d5⟩ := d
  refine ⟨p ▸ d1, x, ?_, d3, d4, d5⟩
  rw [h, List.getElem?_set_ne, d2]
  rintro rfl
  cases e.symm.trans d2
  simp [(I.settled e d3 d4).1] at w
theorem moves_reply (hG : G.Ok) (c r held sum tags) : Moves (F := F) (Φ := Φ) s ρ (.reply c r held sum tags) := fun D u b I => by
  refine Wp.bind (p := op .look) (wp_look.mono ?_)
  rintro _ _ ⟨rfl, rfl⟩
  rename_i u
  have stay {D' : Desk G} {u' : Base Φ} (n : D'.nonces = D.nonces) (l : D'.listed = D.listed) (e : u'.1.runs = u.1.runs) (p : u'.1.passed = u.1.passed)
      (h : Calm (fun _ => False) (fun _ => False) u.2 u'.2) : After' (F := F) s ρ (.reply c r held sum tags) u b (none, D') u' :=
    ⟨by rw [n, l, e]; exact I.calm hG h fun _ _ _ _ _ _ => id, fun _ => h.valid, fun _ _ d => by rwa [Done, e, p], trivial⟩
  have same := stay rfl rfl rfl rfl (.refl I.pending)
  rw [List.getElem?_map]
  rcases r₀ : u.1.runs[c]? with _ | a
  · exact same
  dsimp only [Option.map]
  rcases n₀ : D.nonces c with _ | ns
  · exact same
  dsimp only
  have R := I.runs c a r₀
  generalize hr : (if a.party ∈ a.dg.1.old then Φ.fill a.dg.1 (bare { r with nonces := if a.dg.2 = [] then ns else r.nonces })
    else { r with nonces := if a.dg.2 = [] then ns else r.nonces }) = r'
  have nm (h : a.dg.2 ≠ []) : nameOf a.dg = (a.dg.1, ns) := by
    obtain ⟨_, h1, h2⟩ := R.named h
    cases n₀.symm.trans h1; exact h2
  have nm' : nameOf (a.dg.1, r' :: a.dg.2) = (a.dg.1, ns) := by
    by_cases h : a.dg.2 = []
    · have : r'.nonces = ns := by rw [← hr]; split_ifs <;> rfl
      simp [nameOf, h, this]
    · exact (nameOf_cons h).trans (nm h)
  refine iteInduction (motive := fun q => Wp _ q _ _) (fun h => ?_) fun _ => same
  refine .bind ((wp_hear _ _ _ _ _ _ u I.pending).mono ?_)
  rintro (_ | ⟨v, y⟩) u₁ ⟨e₁, k₁, heard⟩
  · exact stay rfl rfl (by rw [e₁]) (by rw [e₁]) k₁
  dsimp only
  generalize hD : (if a.wait.bind (·.1) = some .two ∧ (honest a.dg.1.old).head? = some a.party then a.dg.1.to.elim D fun ρ =>
    { D with seeded := update D.seeded (ρ, earlier ((u.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))).take c) + 1) (some v.2) } else D) = D'
  obtain rfl : D' = D := by rw [← hD, R.batch]; exact ite_self _
  have I₁ := I.calm hG k₁ fun _ _ _ _ _ _ => id
  have R₁ := I₁.runs c a r₀
  refine .bind ((wp_op (all_step c r' held v.1 y (Comes s a r' v) fun a' e k e' w g h1 h2 x => ?_)).mono ?_)
  · rw [e₁] at e'; cases r₀.symm.trans e'; exact all_comes w g h1 h2 x
  rw [e₁]
  rintro m u₂ ⟨e₂, p₂, ⟨rfl, l₂, -⟩ | ⟨_, a', o, e', w, comes, l₂, pa, dg, went⟩⟩
  · exact stay rfl rfl l₂ p₂ (e₂ ▸ k₁)
  cases r₀.symm.trans e'
  have t : a'.dg.1 = a.dg.1 := by rw [dg]
  obtain ⟨d, v1, v2⟩ := R.view
  rcases m with _ | m
  · have dead (lead : a.Leads) : a'.wait = none ∧ a'.kept = none := by
      rcases o with (_ | _) | _
      · refine ⟨went.1, went.2.1.trans ?_⟩
        rcases R.stand lead with ⟨_, _, -, h, -⟩ | ⟨_, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, -, h, -⟩ | ⟨h, -⟩
        exacts [h, h, h, by simp [h] at w]
      · cases went.2
      · cases went.2.2
    refine ⟨?_, fun _ => e₂ ▸ k₁.valid, done_set I r₀ w l₂ p₂, trivial⟩
    dsimp only at l₂ ⊢
    rw [l₂, e₂]
    exact I.moved hG r₀ k₁ n₀ nofun pa t (dg ▸ nm') (fun _ _ => rfl) ⟨rfl, rfl, fun _ _ => rfl⟩
      ⟨d, v1, fun lead h => by simp [dead lead] at h⟩ fun lead => .over (dead lead).1 (by simp [(dead lead).2])
  refine .bind ((wp_emit _ _ m u₂ (e₂ ▸ k₁.pending)).mono ?_)
  rintro m' u₃ ⟨e₃, k₃, shown⟩
  rw [e₂] at k₃ shown
  refine ⟨?_, fun _ q => k₃.valid (k₁.valid q), done_set I r₀ w (e₃ ▸ l₂) (e₃ ▸ p₂), trivial⟩
  dsimp only at l₂ ⊢
  rw [e₃, l₂]
  have lt : c < b.1.length := (List.getElem?_eq_some_iff.1 v1).1
  refine I₁.moved hG r₀ k₃ n₀ ?_ pa t (dg ▸ nm') (fun _ k => update_of_ne k ..) ?_ ?_ fun lead => ?_
  · rintro _ ⟨e, -, rfl⟩; exact ⟨nm', rfl⟩
  · simp only [note, v1, Option.elim_some, List.length_set, true_and]
    exact fun c' k => List.getElem?_set_ne (Ne.symm k)
  · simp only [note, v1, Option.elim_some, List.getElem?_set_self lt]
    refine ⟨_, rfl, fun lead _ => ?_⟩
    rw [v2 lead (.inl w), dg, ← hr, if_pos (mem_sdiff.1 (head_mem lead)).1, fill_batch R.batch, (R.nonce ns n₀).2]
  · have old := (mem_sdiff.1 (head_mem lead)).1
    rw [update_self, n₀]
    refine (n₀ ▸ R₁.stand lead).next hG R.ok lead w nm (dg ▸ nm') h.1 (fun e => heard _ rfl e old) pa dg comes went (dg ▸ k₃) fun e => dg ▸ shown e old

end MoulinUnaided.EngineWire.PoolNames
