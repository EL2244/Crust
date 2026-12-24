import Moulin.Proof.Majority.Link.FullDeal
import Moulin.Proof.Majority.Link.FullLaw
import Moulin.Proof.Majority.Roster.LoneFullStep
open Common Common.Hop MoulinUnaided.Whole.KeyStore
noncomputable section
namespace Moulin.Engine.Maj.Full.Strung.Lone
open Classical Finset Moulin.Engine.Maj.Dig
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
open MoulinUnaided.Whole.SeedLayer (upper lower Taking marks Block)
open MoulinUnaided.Whole.KeyStore (Store Tell Cell2 Telling)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] {D : Finset (Fin 256)} {V : Taking F α} {S : Side F It Pad Share Long V.σ}
  {name : Digest G → Piece} {gate : ℕ → ℕ} {ρ : Rules G} {Good : V.σ → Prop} {view : V.σ → Sighted G It} {quiet : (Low F).Q → Bool}
attribute [local irreducible] answer MoulinUnaided.Whole.LatticeCommit.comKeys

theorem opens_quiet {c : ℕ} {u} {w : Ground D V} {j d} (h : (looks w.1)[c]? = some (j, d, none)) :
    (MoulinUnaided.Whole.KeyStore.opens c u).serve (server D V ρ) w = pure (([], u), w) := by
  rw [MoulinUnaided.Whole.KeyStore.opens, serve_look, h]; rfl
theorem host_first {c : ℕ} {x q} {z : St D V} {j d} (h : (looks (world D V z))[c]? = some (j, d, none)) :
    host D V name gate ρ (.move (.reply c x q)) z =
      (fun r => ((none, []), (z.1.1, r.2), ())) <$> server D V ρ (.move (.audit c)) z.1.2 ∨
    host D V name gate ρ (.move (.reply c x q)) z = server D V ρ (.move (.reply c x q)) z.1.2 >>= fun o =>
      (fun r => ((o.1, r.1.1), (r.1.2, r.2), ())) <$> (MoulinUnaided.Whole.KeyStore.opens c z.1.1).serve (server D V ρ) o.2 := by
  rw [host, steps, MoulinUnaided.Whole.KeyStore.layer, serve_look, show looks z.1.2.1 = looks (world D V z) from rfl, h]
  dsimp only
  split_ifs
  · exact .inl ((Law.bind_assoc ..).trans rfl)
  · refine .inr ((Law.bind_assoc ..).trans (congrArg _ (funext fun o => ?_)))
    show _ <$> Prog.serve _ (_ <$> _) _ = _
    rw [← bind_pure_comp _ (MoulinUnaided.Whole.KeyStore.opens c z.1.1), Bridge.fserve_bind, _root_.map_bind]; rfl
theorem deals_first {c : ℕ} {x q} {z : St D V} {a} (hz : Firm ρ (world D V z)) (ha : (world D V z).runs[c]? = some a) (hp : a.dg.past = [])
    (P : Party G → Prop) (hP : ∀ i, P i → Keys.Mates a.dg.t a.seat i ∧ i ∉ G.C ∧
      ∀ b ∈ (world D V z).runs, b.seat = i → b.dg.rid ≠ Digest.rid ⟨a.dg.t, [x]⟩) :
    Redraws (fun r : Option (Out V S) × St D V => (r.1.filter fun _ => digs (world D V r.2) ≠ digs (world D V z)).elim (.pure r) fun o =>
      (unif (Party G → Arc × Arc)).map fun π =>
        let o' := (stack D V S ρ).redeal c (fun i => if P i then some (π i) else none) (o, r.2); (some o'.1, o'.2))
      ((fun r => (flown V S r.1, r.2)) <$> host D V name gate ρ (.move (.reply c x q)) z) := by
  rcases host_first (name := name) (gate := gate) (x := x) (q := q) (looks_first hz ha hp) with e | e <;> rw [e]
  · rw [Functor.map_map]; exact .none _ _ fun _ => rfl
  rw [server, engine_reply, left, Hop.via_bind, _root_.map_bind, _root_.map_bind, LawfulMonad.bind_assoc]
  refine .after (leaves_true _) fun b _ => ?_
  generalize hy : Maj.post ρ (.reply c x q : Move (Low F)) z.1.2.1 b.1 = y
  rcases hy ▸ post_first (F := Low F) hz ha hp x q b.1 with ⟨e1, -⟩ | ⟨e1, -, e2, a', e3, e4, e5, e6, e7⟩
  · have : again (F := Low F) ρ c y = pure y := by
      unfold again; split
      · exact if_neg fun k => by rw [e1] at k; cases k.2.1
      · rfl
    rw [this]
    show Redraws _ (_ <$> _ <$> _)
    rw [Functor.map_map]
    exact .none _ _ fun _ => by simp only [flown, e1]; rfl
  have hc : y.2.runs[c]? = some a' := by rw [e3]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
  have h1 : a'.dg.past.length = 1 := by rw [e5]; rfl
  have : again (F := Low F) ρ c y = (fun T => y.2.redeal ρ c (arcs y.2 a' T)) <$> Coin.unif _ := by
    unfold again; rw [hc]; exact if_pos ⟨rfl, e1, h1⟩
  have fresh (i) (hi : P i) : y.2.Fresh a' i := by
    obtain ⟨⟨k1, k2, k3⟩, k4, k5⟩ := hP i hi
    refine ⟨by rw [e4, e5]; exact k1, by rw [e4, e5]; exact mem_erase.2 ⟨k3, mem_sdiff.2 ⟨k2, k4⟩⟩, ?_⟩
    rw [Option.isNone_iff_eq_none, World.mate, List.find?_eq_none]
    intro b hb k
    obtain ⟨k6, -, k7⟩ : b.seat = i ∧ b.dg.rid.isSome ∧ b.dg.rid = a'.dg.rid := by simpa using k
    rcases List.mem_or_eq_of_mem_set (e3 ▸ hb) with hb | rfl
    · exact k5 b hb k6 (e5 ▸ k7)
    · exact k3 (k6.symm.trans e4)
  have some' (π) : ∃ s, (y.2.redeal ρ c π).1 = some s := redeal_some hc (by rw [e5]; nofun) e6 π
  let g (T : Table G) : Option (Out V S) × St D V := let u := y.2.redeal ρ c (arcs y.2 a' T)
    (flown V S (u.1, []), (z.1.1, u.2, b.2, z.1.2.2.2), ())
  have quiet (T) : (MoulinUnaided.Whole.KeyStore.opens c z.1.1).serve (server D V ρ) ((y.2.redeal ρ c (arcs y.2 a' T)).2, b.2, z.1.2.2.2) =
      pure (([], z.1.1), (y.2.redeal ρ c (arcs y.2 a' T)).2, b.2, z.1.2.2.2) := opens_quiet (j := a'.seat) (d := a'.dg) (by
    rw [looks, redeal_view _ (fun _ _ => rfl), List.getElem?_map, hc, Option.map_some, e7])
  have form := Redraws.flat (Z := V.Z ⊕ Point ⊕ Option Piece) (W := Two V.V Cell2) (κ := fun r : Option (Out V S) × St D V =>
    (r.1.filter fun _ => digs (world D V r.2) ≠ digs (world D V z)).elim (.pure r) fun o => (unif (Party G → Arc × Arc)).map fun π =>
      let o' := (stack D V S ρ).redeal c (fun i => if P i then some (π i) else none) (o, r.2); (some o'.1, o'.2)) g (by
    rw [PMF.bind_map, ← flat_refit a'.seat P (fun i hi => (mem_erase.1 (fresh i hi).2.1).1) g]
    refine congrArg _ (funext fun T => ?_)
    obtain ⟨s, hs⟩ := some' (arcs y.2 a' T)
    have hd : digs (y.2.redeal ρ c (arcs y.2 a' T)).2 ≠ digs (world D V z) := by rw [digs_redeal]; exact e2
    simp only [Function.comp_apply, g, flown, hs, Option.map_some, Option.filter_some, decide_eq_true hd, if_true,
      Option.elim_some, world, redeal_redeal y.2 c a' hc h1 e6, arcs_refit y.2 a' T P _ fresh]
    refine congrArg (PMF.map · _) (funext fun π => ?_)
    obtain ⟨s', hs'⟩ := some' fun i => (if P i then some (π i) else none).or (arcs y.2 a' T i)
    simp only [hs', Option.map_some])
  rw [this]
  convert form using 1
  exact congrArg (Prog.draw _) (funext fun i => congrArg (fun p => _ <$> _ <$> p) (quiet _))
variable (hS : Sound V S Good view quiet)
include hS
theorem forms_first {c : ℕ} {x q} {z : St D V} {a o} (hz : Firm ρ (world D V z) ∧ Good (post D V z)) (ha : (world D V z).runs[c]? = some a)
    (hp : a.dg.past = []) (h : Can (ν V) (host D V name gate ρ (.move (.reply c x q)) z) o) (hd : digs (world D V o.2) ≠ digs (world D V z)) :
    o.1.1.isSome ∧ x.nonces a.seat = .inl c := by
  rcases host_first (name := name) (gate := gate) (x := x) (q := q) (looks_first hz.1 ha hp) with e | e <;> rw [e] at h
  · obtain ⟨r, hr, rfl⟩ := h.map
    exact absurd ((digs_paired (It := It) (paired_of_can (of_server hr).1)).1 rfl) hd
  obtain ⟨y, hy, h⟩ := h.bind
  obtain ⟨r, hr, rfl⟩ := h.map
  have k := same_move hS (y := .reply c x q) trivial hz hy
  have e := can_serve (wt := weight (It := It) (.reply c x q)) (fun n (w w' : Ground D V) => n = 0 → digs w'.1 = digs w.1)
    (fun w => Firm ρ w.1 ∧ Good w.2.1) (fun _ _ _ _ => rfl)
    (fun y w o n w' hn hw hy ho h e => (h (by omega)).trans ((same_call hS hw (hy.trans hn) ho).2.1 (by omega)))
    (fun y w o hw hy ho => (same_call hS hw hy ho).1.1) zero_le_one (weighs_opens _ c _) k.1 hr rfl
  replace hd : digs y.2.1 ≠ digs (world D V z) := e ▸ hd
  obtain ⟨u, e' | ⟨a', -, e1, -, T, e'⟩⟩ := paired_of_can (of_server hy).1 <;>
    rcases post_first (F := Low F) hz.1 ha hp x q u with ⟨k1, k2⟩ | ⟨k1, k2, -, b, k3, -, k4, k5, -⟩
  · exact absurd ((congrArg (digs ·.2) e').trans k2) hd
  · exact ⟨(congrArg (·.1.isSome) e').trans k1, k2⟩
  · rw [k1] at e1; cases e1
  · refine ⟨?_, k2⟩
    obtain ⟨s, hs⟩ := redeal_some (ρ := ρ) (c := c) (a := b) (k3 ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1)
      (by rw [k4]; nofun) k5 (arcs _ a' T)
    exact (congrArg (·.1.isSome) e').trans (congrArg Option.isSome hs)
omit hS in
theorem of_init {o} (h : Can (ν V) (raise ((game D V name gate ρ).first ())) o) :
    ∃ y, Can V.ν V.init y ∧ world D V o.2 = .empty ∧ post D V o.2 = y.2 := by
  have e : (game D V name gate ρ).first () = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((layered D name gate V ρ true 0 fun _ : Unit => pure none).first ()).serve ((oracles Unit).inner V.V) () := rfl
  replace h := ((congrArg raise e).trans (raise_map _ _)) ▸ h
  obtain ⟨o₀, ho, rfl⟩ := h.map
  have h := (raise_inner V _).trans (congrArg (_ <$> ·) (flip_beside V _)) ▸ ho
  clear ho
  obtain ⟨o', ho, rfl⟩ := h.map
  obtain ⟨k, -, ho⟩ := ho.left.bind
  obtain ⟨y, hy, ho⟩ := ho.bind
  cases ho.pure
  exact ⟨y, hy, rfl, rfl⟩
theorem lawful : (stack D V S ρ).Lawful (game D V name gate ρ)
    (fun z => Firm ρ (world D V z) ∧ Good (post D V z)) (sees D V view) fun z => Has (world D V z) where
  init r hr := by
    rw [Keys.below, Bridge.lawM_ofLaw] at hr
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨y, hy, e⟩ := of_init ⟨_, _, hb⟩
    have := hy.leaves hS.init
    exact ⟨⟨e.1 ▸ firm_empty, e.2 ▸ this.1⟩, by simp only [sees, e.1]; rfl, fun g L => (congrArg (S.pads · g L) e.2).trans (this.2 g L)⟩
  look z := by
    obtain ⟨r, h1, h2⟩ := hS.look (post D V z.1)
    have a : (game D V name gate ρ).law (.move .look) z = .pure (((sees D V view z.1).runs, []), z) := by
      rw [law_eq, host_pass rfl, server_look]; exact PMF.pure_map _ _
    have b : (game D V name gate ρ).law (.move (.base (.inl S.look))) z = .pure ((some r, []), z) := by
      rw [law_eq, host_pass rfl, server, engine_base (F := Low F) hS.outer.1, h1]; exact PMF.pure_map _ _
    refine (Dig.run_bind (move .look) _ z).trans ?_
    rw [move, run_call, a, PMF.pure_bind, Dig.run_bind, move, run_call, b, PMF.pure_bind, Dig.run_pure]
    simp only [Option.elim_some, h2]; rfl
  free x z hx r hr := by
    have h := can_of_law hr
    rcases x with ((y | s) | _ | _ | _ | _ | _ | _) | p <;> try cases hx
    all_goals
      rw [host_pass rfl] at h
      obtain ⟨b, hb, e⟩ := h.map
      rw [← show _ = r.2.1 from congrArg Prod.snd e]
    · obtain ⟨hb, e⟩ := of_server hb
      refine Prod.ext (Prod.ext rfl ?_) rfl
      have : (b.2.1, b.2.2.1) = (z.1.1.2.1, z.1.1.2.2.1) := by
        by_cases ho : (Low F).outer (y, none)
        · obtain ⟨o, ho, e⟩ := (engine_base ho _ ▸ hb).map
          exact (congrArg Prod.snd e).symm.trans (Prod.ext rfl (ho.leaves (hS.free y _ hx)))
        · exact congrArg Prod.snd (engine_inner ho _ ▸ hb).pure
      exact Prod.ext (Prod.mk.inj this).1 (Prod.ext (Prod.mk.inj this).2 e)
    all_goals rw [still_call rfl hb]
  keeps y z hz r hr := by
    simp only [sees_digs (view := view)]
    have late {y : Later G It} (hr : r ∈ (Dig.run (game D V name gate ρ) (later V S y) z).support) :
        (Firm ρ (world D V r.2.1) ∧ Good (post D V r.2.1)) ∧ world D V r.2.1 = world D V z.1 := by
      obtain ⟨o, ho, -, e⟩ := of_later hS hr
      rw [e]; exact ⟨⟨hz.1, (ho.leaves (hS.step y _ hz.2)).1⟩, rfl⟩
    cases y with
    | start j t => obtain ⟨o, ho, -, e⟩ := of_move hr; have := same_step hS (x := .start j t) rfl hz ho
                   rw [e]; exact ⟨this.1.1, this.2, fun i d h => ⟨(this.1.2.1 i d h).1, funext fun j => congrFun (this.1.2.1 i d h).2 _⟩⟩
    | reply c x q => obtain ⟨o, ho, -, e⟩ := of_move hr; have := same_step hS (x := .reply c x q) rfl hz ho
                     rw [e]; exact ⟨this.1.1, this.2, fun i d h => ⟨(this.1.2.1 i d h).1, funext fun j => congrFun (this.1.2.1 i d h).2 _⟩⟩
    | gate c l v => obtain ⟨o, ho, -, e⟩ := of_move hr; have := of_gate hS hz ho
                    rw [e]; exact ⟨this.1.1, this.2, fun i d h => ⟨(this.1.2.1 i d h).1, funext fun j => congrFun (this.1.2.1 i d h).2 _⟩⟩
    | other e => exact e.elim
    | _ => exact ⟨(late hr).1, congrArg digs (late hr).2, fun i d h => by
        simp only [stack, (late hr).2]; exact ⟨h, trivial⟩⟩
  has c x q z hz r hr _ i d hc := by
    obtain ⟨o, ho, -, e⟩ := of_move hr
    have hT := (same_step hS (x := .reply c x q) rfl hz ho).1.1.1
    rw [e] at hc ⊢
    obtain ⟨a, ha, h⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans hc)
    obtain ⟨rfl, rfl, h'⟩ : a.seat = i ∧ a.dg = d ∧ a.wait.bind (·.1) = some .one := by simpa only [Prod.mk.injEq] using h
    obtain ⟨⟨_, k⟩, hw, rfl⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨l, s, hl, hs, he⟩ := (hT c a ha).wait _ hw
    obtain ⟨rest, ⟨s₀, s₁, s₂, e, e₀, e₁, -⟩, -⟩ := End.starts_steps ρ a.dg.t a.seat
    have h2 : 2 ≤ l.length := by
      rw [e] at hs
      rcases l with _ | ⟨_, _ | ⟨_, l⟩⟩
      · cases (Flow.fly.inj hs).1; cases he.trans e₀
      · cases (Flow.fly.inj hs).1; cases he.trans e₁
      · simp
    exact ⟨a, hT.mate ha (List.ne_nil_of_length_pos (by omega)), by omega⟩
  forms c x q z hz y hy hp r hr hd := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans hy)
    obtain ⟨o, ho, e1, e2⟩ := of_move hr
    rw [sees_digs, sees_digs, e2] at hd
    have := forms_first (It := It) hS hz ha hp ho hd
    exact ⟨by rw [e1, flown, Option.isSome_map]; exact this.1, this.2⟩
  deals c x q z P hz y hy hp hP := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans hy)
    refine (run_move _ _ z).symm ▸ redrawn (deals_first (S := S) hz.1 ha hp P fun i hi => ⟨(hP i hi).1, (hP i hi).2.1,
      fun b hb => (hP i hi).2.2 _ (List.mem_map_of_mem hb)⟩) _ fun o s T => ?_
    simp only [sees_digs]
    cases o.filter fun _ => digs (world D V s) ≠ digs (world D V z.1)
    · rw [Option.elim_none, Option.elim_none, PMF.pure_map]
    · exact Eq.symm (PMF.map_comp _ _ _)
  redeals c π o s := ⟨congrArg (Dig.View.mk · _ _) (redeal_view _ (fun _ _ => rfl) π), rfl⟩
  gate c l rid z hz y hy π₀ := by
    refine (run_move _ _ z).symm ▸ redrawn (κ := fun r => if r.1.isSome then (unif _).map fun π =>
      let o := (stack D V S ρ).regate y.2.1.1.old (merge y.2.1.1 π π₀) r.2; (some o.1, o.2) else .pure r) ?_ _ fun a b c => ?_
    · rcases host_gate (name := name) (gate := gate) (ρ := ρ) (c := c) (l := l) (v := S.rid rid) z.1 with e | ⟨k, f, e⟩ <;> rw [e]
      · exact .ret _ rfl
      rw [server, Functor.map_map, Functor.map_map]
      rcases engine_gate (K := V) (ρ := ρ) (c := c) (l := l) (v := (S.rid rid, k)) (z.1.1.2.1, z.1.1.2.2.1) with
        e | ⟨a, ha, e', ht, e⟩ <;> rw [e]
      · exact .ret _ rfl
      · obtain rfl : (a.seat, a.dg, a.wait.bind (·.1)) = y := by
          simpa [sees, show (world D V z.1).runs[c]? = some a from ha] using hy
        rw [left, Hop.via_map, Functor.map_map]
        refine ((hS.gate _ e' _ π₀).via _).map _ fun ⟨o, k⟩ => ?_
        cases o
        · rw [if_neg (by exact Bool.false_ne_true), if_neg (by exact Bool.false_ne_true), if_neg (by exact Bool.false_ne_true),
            PMF.pure_map]; rfl
        · simp only [Option.map_some, Option.isSome_some, if_true, PMF.map_comp, ht]; rfl
    · dsimp only; split
      · rw [PMF.map_comp]; rfl
      · rw [PMF.pure_map]
  regates _ _ _ := rfl
  pads y z hz r hr := by
    cases y with
    | start j t => obtain ⟨o, ho, -, e⟩ := of_move hr
                   exact e ▸ (same_step hS (x := .start j t) rfl hz ho).1.2.2
    | reply c x q => obtain ⟨o, ho, -, e⟩ := of_move hr
                     exact e ▸ (same_step hS (x := .reply c x q) rfl hz ho).1.2.2
    | gate c l v => obtain ⟨o, ho, -, e⟩ := of_move hr; exact e ▸ (of_gate hS hz ho).1.2.2
    | other e => exact e.elim
    | net g j x => exact pads_later hS (.net g j x) hz.2 hr
    | relay g j L => exact pads_later hS (.relay g j L) hz.2 hr
    | turn c x => exact pads_later hS (.turn c x) hz.2 hr
  fresh y z t hz := by
    cases y with
    | net r j x => exact fresh_later hS (.net r j x) z t
    | relay r j L => exact fresh_later hS (.relay r j L) z t
    | turn c x => exact fresh_later hS (.turn c x) z t
    | _ => exact (PMF.bind_pure _).symm
  repads s g L j π := ⟨rfl, by simp only [sees, hS.views], (hS.refits ..).1, (hS.refits ..).2⟩
end Moulin.Engine.Maj.Full.Strung.Lone
