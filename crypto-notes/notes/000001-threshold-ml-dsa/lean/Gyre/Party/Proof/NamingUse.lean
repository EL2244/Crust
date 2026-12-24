import Gyre.Party.Proof.NamingTags
/-! # Naming: requests, masks, certificates and gifts -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

theorem fair_rest (h : w.Takes d M a) (p : ℕ × Bytes → Bool) (hp : ∀ y ∈ a, w.Good d M y.1 y.2 → p y = false) :
    (d.name ((a.filter p).map (·.1))).book.Fair w.C w.x := fair_name h.sorted.toFirm h.fair fun j hj => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
  exact ⟨h.sorted.ans.1.2 _ (List.mem_map_of_mem h1), by_contra fun hC => by rw [hp y h1 (h.good y h1 hC)] at h2; cases h2⟩
theorem tell_moves (hw : w.Fine) {v k} (h : w.Takes d (.tell v k) a) (hm : d.mode = .running) : w.Moves d (.tell v k)
    (if d.task.kind = .reshare then d.given w.O a else d.signature w.O w.E w.dec w.assemble (v.map Prod.snd).length (k.map Prod.snd) a).2 := by
  have n := h.node (.inl hm)
  have f := h.sorted.toFirm
  split <;> rename_i q
  · refine ⟨fair_rest h _ fun y _ g => decide_eq_false (not_not.2 ?_), .inl rfl⟩
    have := g.2
    rw [hm] at this
    exact (if_pos q).mp this
  obtain ⟨lk, sz, tg, gr⟩ := n.gram
  unfold Lead.signature
  rw [List.length_map]
  have good (y) (hy : y ∈ a) (hC : y.1 ∉ w.C) : ∃ t : Bytes, y.2 = 10 :: pack (v.map (pt y.1)) ++ t ∧ t.length = 0 := by
    have := (h.good y hy hC).2
    rw [hm] at this
    exact ⟨[], ((if_neg q).mp this).trans (List.append_nil _).symm, rfl⟩
  cases e : d.decoded w.dec a 10 v.length 0 with
  | none =>
    obtain ⟨l, e₀, hl⟩ := formed_true h.sorted.ans 10 good
    exact ⟨(congrArg (fun c : Lead => c.book.Fair w.C w.x) e₀).mpr (h.name hl).fair, .inl rfl⟩
  | some r =>
  obtain ⟨g, d'⟩ := r
  obtain ⟨⟨l, rfl, hl⟩, -⟩ := decoded_true hw f h.task h.sorted.ans (fun x hx => n.low.1 _ (List.mem_map_of_mem hx)) (sz (h.task ▸ q)) 10
    good e
  have t := h.name hl
  dsimp only [Option.elim_some]
  generalize (do let s ← d.task.sharing; _ : Option Bytes) = σ
  cases σ with
  | none => exact ⟨t.fair, .inl rfl⟩
  | some σ =>
  have wt : Waits { d.name l with view := w.O.view d.view 15 [], plan := k.map Prod.snd } := ⟨hm, lk, by rwa [tagOf_map]⟩
  have na : ¬ Asked { d.name l with view := w.O.view d.view 15 [], plan := k.map Prod.snd } := fun z => by
    have := z.2.2.2; rw [tagOf_map] at this; simp [this] at tg
  have l3 := h.sorted.locked lk
  refine ⟨t.fair, .inr ⟨k, ⟨rfl, .refl _, rfl, rfl, rfl, rfl, h.sorted.side, fun _ _ _ => rfl⟩, .inr ⟨rfl, wt,
    ⟨h.task, ⟨{ t.sorted.toFirm with }, fun _ => ⟨h.sorted.noGifts, h.sorted.tagged, h.sorted.none, ⟨fun z => (nomatch hm.symm.trans z),
      h.sorted.stage.2⟩, nofun, fun z => absurd z na, fun _ => l3, fun z => absurd h.sorted.side z⟩⟩, fun z => (nomatch hm.symm.trans z),
      fun _ => ⟨rfl, n.low.2, gr, fun _ _ z => by simp [z, tagOf] at tg, fun z => (nomatch hm.symm.trans z), n.zero⟩, h.free,
      fun z => (nomatch hm.symm.trans z), h.statements, fun _ z => absurd wt z, fun z => absurd z na⟩, fun i _ _ z hz => ?_⟩⟩⟩
  show w.At { d.name l with view := w.O.view d.view 15 [], plan := k.map Prod.snd, mode := d.mode } k i z
  unfold World.At at hz ⊢
  dsimp only
  rw [hm] at hz ⊢
  refine ⟨hz.1, hz.2.imp (fun z => by rcases z.1 with z | z <;> first | omega | cases z) fun ⟨r, p, r1, r2, r3, s⟩ => ⟨r, p, r1, r2, r3, s.imp (fun s => ⟨?_, s.2⟩) id⟩⟩
  rw [s.1]
  have : w.x.kind ≠ .reshare := h.task ▸ q
  cases k <;> simp [tagOf] at tg <;> simp [World.arrive, Plan.map, this, Lead.name]
theorem store_moves (hw : w.Fine) {rho t s1} (h : w.Takes d (.store rho t s1) a) (hm : d.mode = .running) :
    w.Moves d (.store rho t s1) (d.stored w.O w.E w.Ends rho t a).2 := by
  unfold Lead.stored
  split
  · exact ⟨h.fair, .inl rfl⟩
  refine ⟨fair_rest h _ fun y _ g => decide_eq_false fun z => ?_, .inl rfl⟩
  have := g.2
  rw [hm] at this
  rcases this with e | ⟨-, _, _, _, e, q⟩
  · exact z.2 e
  · cases e; exact z.1 q
theorem sign_moves (hw : w.Fine) {A} (h : w.Shape c M A) (hb : c.book.Fair w.C w.x) (m parties approvals) :
    (c.sign w.O m parties approvals).2 = c ∨ Waits c ∧ c.side = .none ∧ w.Moves c M (c.sign w.O m parties approvals).2 ∧
      (c.sign w.O m parties approvals).2.log.length = c.log.length + 1 := by
  unfold Lead.sign
  split
  swap; · exact .inl rfl
  rename_i k hm hp
  dsimp only
  split
  · exact .inl rfl
  rename_i ok
  have n := h.node (.inl hm)
  have f := h.tidy.toFirm
  obtain ⟨g, rfl, rfl⟩ : ∃ g, M = .ask g ∧ k = fun m => (g m).map Prod.snd := by
    have := n.plan.symm.trans hp
    cases M <;> cases this
    exact ⟨_, rfl, rfl⟩
  obtain ⟨lk, sg, gr⟩ := n.gram
  obtain ⟨t1, t2, -, ⟨-, t4⟩, -, -, t7, t8⟩ := h.tidy.live h.live
  have wt : Waits c := ⟨hm, lk, by rw [hp]; simp [tagOf]⟩
  have sd : c.side = .none := by_contra fun z => (t8 z).2.2.2.2 hm lk _ hp
  generalize hc : (if parties = [] then 7 :: m else 10 :: (putParties parties ++ approvals.flatten) ++ m : Bytes) = co
  generalize hX : ({ c with view := _, idle := _, tried := 0, plan := _, set := [] } : Lead) = X
  have fx : Firm w.O X := hX ▸ { f with }
  obtain ⟨-, -, m3, -⟩ := msg_send (d := X) co [] .running 0
  have ll : X.log = c.log := hX ▸ rfl
  have td := fx.sends (common := co) (own := []) (mode := .running) (S := False) (A := True) (L := True) (hX ▸ sd) (hX ▸ t1)
    (hX ▸ t4 (by rw [hm]; nofun)) nofun (by rw [← hc]; split <;> nofun) (.inl rfl) (.inl (hX ▸ t2)) fun _ => ⟨ll ▸ t7 lk, hX ▸ t2⟩
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := td.live nofun
  have st : struck (X.send co [] .running).2 = { c with idle := (c.view, c.plan), tried := 0, set := [], mode := .running } := by
    subst hX; simp [struck, Lead.send]
  refine .inr ⟨wt, sd, ⟨hX ▸ hb, .inr ⟨g m, ⟨hX ▸ rfl, hX ▸ .refl _, hX ▸ rfl, hX ▸ rfl, hX ▸ rfl, hX ▸ rfl, hX ▸ sd, fun k hk i =>
    (msg_old _ _ _ (ll ▸ hk) i).trans (hX ▸ rfl)⟩, .inl ⟨ll ▸ m3, ⟨hX ▸ h.task, ⟨td.toFirm, fun _ => ⟨u1, u2, u3, u4, u5, fun _ => u6 trivial,
      fun _ => u7 trivial, u8⟩⟩, nofun, fun _ => ⟨hX ▸ rfl, hX ▸ n.low m, hX ▸ (gr m).2, fun _ _ z => by simpa [z, tagOf] using (gr m).1, nofun,
      hX ▸ n.zero⟩, fun z => absurd rfl z, nofun, hX ▸ h.statements, fun z => absurd z (u6 trivial).2.ne, fun _ => ⟨.ask g, ?_, ?_, fun i _ _ z hz => ?_⟩⟩,
      fun i hi hC y coins rep z hy ht => ?_⟩⟩⟩, ll ▸ m3⟩
  · rw [st]; exact ⟨n.plan, n.low, ⟨lk, sg, gr⟩, nofun, nofun, n.zero⟩
  · rw [st]; exact ⟨rfl, wt.2⟩
  · rw [st]
    unfold World.At at hz ⊢
    rw [hm] at hz
    exact hz
  rw [← ll, msg_new, List.getD_nil, List.append_nil] at ht
  have hi : i ∈ c.members := by subst hX; exact hi
  have key : w.Is c.batch i y ∧ ∃ r : Run, ∃ y' : Member, (y' = y ∨ y' = { y with approved := none }) ∧ r.members = c.members ∧
      r.got.length = c.members.length ∧ r.vote = .none ∧ r.view = w.O.view c.view 7 m ∧ r.locked = c.locked ∧ r.shown = c.shown ∧
      (rep, z) = y'.enter w.O w.E w.Ends (some { w.me i with fresh := coins }) ⟨[], []⟩ r ((g m).map (pt i)) := by
    subst hc
    split at ht
    · obtain e | ⟨hI, r, r1, r2, r3, r4, r5, r6, r7, e⟩ := take_node hy hm (by simp [tagOf]) coins (kind := 7) (by decide) m
      · cases e.symm.trans ht
      have ht := e.symm.trans ht
      simp only [Member.run, r5, r6, lk, Plan.map, show (7 : Fin 256).val = 7 from rfl] at ht
      rw [if_neg (by simp)] at ht
      split at ht
      swap; · cases ht
      exact ⟨hI, ⟨r.members, r.got, _, _, true, r.shown, r.vote⟩, _, .inr rfl, r1, r2, r3, r4 ▸ rfl, lk.symm, r7, (Except.ok.inj ht).symm⟩
    · rename_i ne
      obtain e | ⟨hI, r, r1, r2, r3, r4, r5, r6, r7, e⟩ := take_node hy hm (by simp [tagOf]) coins (kind := 10) (by decide)
        (putParties parties ++ approvals.flatten ++ m)
      · cases e.symm.trans ht
      have ap : y.approvals w.O (putParties parties ++ approvals.flatten ++ m) = some (putParties parties ++ approvals.flatten).length := by
        have := not_not.1 fun z => ok (.inr ⟨ne, z⟩)
        rw [h.task, ← show y.task = w.x from hI.task] at this
        exact this
      have ht := e.symm.trans ht
      simp only [Member.run, r5, r6, lk, Plan.map, show (10 : Fin 256).val = 10 from rfl, ap, Option.elim_some, List.drop_left] at ht
      rw [if_neg (by simp)] at ht
      exact ⟨hI, ⟨r.members, r.got, _, _, true, r.shown, r.vote⟩, _, .inl rfl, r1, r2, r3, r4 ▸ rfl, lk.symm, r7, (Except.ok.inj ht).symm⟩
  obtain ⟨hI, r, y', ey, r1, r2, r3, r4, r5, r6, e⟩ := key
  have tg := (gr m).1
  have se : settle (g m) = g m := by cases q : g m <;> first | rfl | simp [q, tagOf] at tg
  have := entered (c := (X.send co [] .running).2) (N := g m) (y := y') (i := i) hw (h.task ▸ f.valid) (r := r)
    (by subst hX; rcases ey with rfl | rfl; exacts [hI, { hI with }]) (hX ▸ h.task) rfl fx.members.nodup (hX ▸ hi) (hX ▸ r1) (hX ▸ r2) r3
    ⟨by simp [tg], fun K q => by simp [q, tagOf] at tg⟩ (hX ▸ r4) (by subst hX; simp [Lead.send, r5, tg]) (by
      subst hX; rw [r6]; cases q : g m <;> first | rfl | simp [q, tagOf] at tg) coins ⟨[], []⟩
  rw [← e, se] at this
  exact ⟨this.1, fun _ => this.2.1, by rcases ey with rfl | rfl <;> exact this.2.2⟩
end Gyre.Party.Naming
