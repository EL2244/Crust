import Refine.MoulinMajorityFull.Proof.ClaimKeepsFirst
import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunWire
import Refine.MoulinMajorityFull.Proof.ClaimSideKeep
import Refine.MoulinMajorityFull.Proof.JoinReportKeys
open Common MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

theorem path_keeps {Q γ σ : Type} {R : Q → Type} {act : (x : Q) → σ → R x → σ → Prop} {I : σ → Prop}
    (hI : ∀ x z r z', act x z r z' → I z → I z') {p : Common.Prog Q R γ} {z z' : σ} {b : γ} (hp : Approvals.Path act p z b z')
    (h : I z) : I z' := by
  induction p generalizing z with
  | ret a => obtain ⟨-, rfl⟩ := hp; exact h
  | draw _ k ih => obtain ⟨c, hc⟩ := hp; exact ih c hc h
  | ask x k ih => obtain ⟨y, z1, ha, hc⟩ := hp; exact ih y hc (hI x z y z1 ha h)

variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem below_keeps {X : Tables} {I : OnState G → Prop}
    (hI : ∀ (ch : Pick) (s : OnState G) (x : ByteMove G) (f : Feed), I s → I (joined (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1))
    {γ : Type} {p : Dn G γ} {z z' : Hosts G × Lower k last × List Point} {b : γ}
    (hp : Approvals.Path (GateRun k last X) p z b z') (h : I ((z.2.1.1.1, z.2.1.1.2), (z.2.1.2.1.1, z.2.1.2.2))) :
    I ((z'.2.1.1.1, z'.2.1.1.2), (z'.2.1.2.1.1, z'.2.1.2.2)) := by
  refine path_keeps (I := fun z : Hosts G × Lower k last × List Point => I ((z.2.1.1.1, z.2.1.1.2), (z.2.1.2.1.1, z.2.1.2.2)))
    ?_ hp h
  rintro (x | e) z1 r1 z2 ha h1
  · refine path_keeps (I := fun z : Lower k last × List Point => I ((z.1.1.1, z.1.1.2), (z.1.2.1.1, z.1.2.2))) ?_ ha h1
    rintro y ⟨b1, l1⟩ r2 ⟨b2, l2⟩ hl h2
    obtain ⟨ch, -, pts, hby, -⟩ := lowerAct_by k last X y b1 l1 r2 b2 l2 hl
    have e := (lowerBy_wireAt' k last X ch y b1 0).2
    rw [hby] at e
    have e' : b2 = _ := e
    rw [e']
    exact hI _ _ y _ h2
  · exact e.elim

theorem side_first (d : Drawn) : ∀ s, ∀ t ∈ ((fedQ k N fin out last).first (Tables.of k r d) s).support,
    Side k N fin out last pq (Tables.of k r d) ({ pk := fun j => (k.K.gen (s j)).1, seeds := s } : World (partyQ pq) _) t.1 := by
  obtain ⟨A, B, hA, hB, hF⟩ := first_form k N fin out last
  intro s t ht
  have e : ((fedQ k N fin out last).first (Tables.of k r d) s).map (·.1) = PMF.pure ((({ pk := fun h => (k.K.gen (s h)).1 } : St G),
      (({ pk := fun h => (k.K.gen (s h)).1 } : Hosts G), ((A s, ((), (GameState.init : GameState G))), B s))) :
        (beside k (relayPlain k N fin) out last).σ) := by
    show (tracedAt (Tables.of k r d).pt ((besideProg k (relayPlain k N fin) out last).first s)).map (·.1) = _
    rw [tracedAt_fst]
    show fixed _ ((fun r => r.1.2) <$> (popFeed (Party G → Dig) (Hop.raise ((beside k (relayPlain k N fin) out last).first ())) [s]).via
      (toPoint k (relayPlain k N fin) out last)) = _
    rw [hF, popFeed_pop ⟨rfl, HEq.rfl⟩, cast_eq]
    rfl
  have ht1 : t.1 ∈ (((fedQ k N fin out last).first (Tables.of k r d) s).map (·.1)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨t, ht, rfl⟩
  rw [e] at ht1
  rw [(PMF.mem_support_pure_iff _ _).1 ht1]
  exact ⟨⟨fun h p hp => by simp [Beside.st] at hp, List.Pairwise.nil, fun x hx => by simp [Beside.st] at hx,
      fun h p hp => by simp [Beside.st] at hp⟩,
    ⟨fun h p hp => by simp [Beside.st] at hp, fun h p hp => by simp [Beside.st] at hp, fun h n y d d' h1 => by
      simp [World.ledger] at h1⟩,
    batchKeyed_nil (hA s).2.1, keysMade_init rfl (hA s).2.2.1, fun h p hp => by simp [Beside.st] at hp,
    pairsLong_nil (hB s).2.2.2, fun h p hp => by simp [Beside.st] at hp, fun h p hp => by simp [Beside.st] at hp⟩

theorem move_ask_log {P : Program G} {X : Tables} (w : World P X) (u : Fin 3 → Sixty) (h : Party G) (x : Public) (f : Fault) (c : ℕ) :
    (World.move k N P X u (.ask h x f c) w).2.started = w.started ∧
    (((World.move k N P X u (.ask h x f c) w).1 = .word false ∧ (World.move k N P X u (.ask h x f c) w).2.log = w.log) ∨
      w.proc h ≠ none ∧ ∃ ro dk, (World.move k N P X u (.ask h x f c) w).2.log =
        ⟨h, (w.started h).1, ro, x, (World.move k N P X u (.ask h x f c) w).1, dk⟩ :: w.log) := by
  simp only [World.move]
  split
  · next s hs =>
    split_ifs
    · unfold World.take
      split
      · split_ifs
        all_goals first
          | exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
          | exact ⟨rfl, .inr ⟨by rw [hs]; exact Option.some_ne_none _, _, _, rfl⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩

theorem side_step {X : Tables} {n n' : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (x : Move G) (u : Fin 3 → Sixty)
    (ht : Tied k N fin out last X pq n hist w t) (hs : Side k N fin out last pq X w t) :
    ∀ res ∈ ((fedQ k N fin out last).step X x u t).support, (World.move k N (partyQ pq) X u x w).1 = res.1 →
      Tied k N fin out last X pq n' hist' (World.move k N (partyQ pq) X u x w).2 res.2.1 →
      Side k N fin out last pq X (World.move k N (partyQ pq) X u x w).2 res.2.1 := by
  intro res hres hz hafter
  obtain ⟨s', d', b', hpath, e⟩ := fed_path k N fin out last X x u t res hres
  rw [e] at hafter ⊢
  have hinj : ∀ x ∈ s'.committees, ∀ x' ∈ s'.committees, x.2.2 = x'.2.2 → x = x' := hafter.committees.inj
  have hk : BatchKeyed (Beside.below ((s', d', unfeed b') : Beside k N fin out last)) :=
    below_keeps k last (I := BatchKeyed) (fun ch s x f a => batchKeyed_wire k X ch a x f) hpath hs.keyed
  have hm : KeysMade (Beside.below ((s', d', unfeed b') : Beside k N fin out last)) :=
    below_keeps k last (I := KeysMade) (fun ch s x f a => keysMade_wire k X ch a x f) hpath hs.keysMade
  have ho : OwnersS s' := (owners_host k N x hs.owners).path hpath
  have hlg : PairsLong (Beside.below ((s', d', unfeed b') : Beside k N fin out last)).2.1 :=
    below_keeps k last (I := fun s => PairsLong s.2.1) (fun ch s x f a => pairsLong_wire k X ch x s.1.1 (s.1.2.2, s.2) f a)
      hpath hs.long
  suffices a : RelaySide s' ∧ LogSide s' (World.move k N (partyQ pq) X u x w).2 ∧ PartsKept s' ∧ PacksKept s' from
    ⟨a.1, a.2.1, hk, hm, ho, hlg, a.2.2.1, a.2.2.2⟩
  have h0 := And.intro hs.runParts hs.packs
  have hr := hs.relay
  have hl := hs.log
  cases x with
  | ora z =>
    obtain rfl : s' = t.st := (leafs_map (P' := fun a : _ × St G => a.2 = t.st) fun _ => rfl).path hpath
    exact ⟨hr, hl, h0⟩
  | fn f =>
    obtain rfl : s' = t.st := (leafs_map (P' := fun a : _ × St G => a.2 = t.st) fun _ => rfl).path hpath
    exact ⟨hr, hl, h0⟩
  | committee ρ data =>
    have a : Leafs (fun a : Bool × St G => a.2 = t.st ∨ ∃ y, a.2 = { t.st with committees := y :: t.st.committees })
        (St.host k N (.committee ρ data) t.st) := by
      refine leafs_bind fun y => ?_
      cases y with
      | none => exact leafs_pure (.inl rfl)
      | some _ => exact leafs_map fun _ => .inr ⟨_, rfl⟩
    have hw : (World.move k N (partyQ pq) X u (.committee ρ data) w).2.log = w.log ∧
        (World.move k N (partyQ pq) X u (.committee ρ data) w).2.started = w.started := by
      simp only [World.move]; split_ifs <;> exact ⟨rfl, rfl⟩
    rcases a.path hpath with a | ⟨y, a⟩ <;> (dsimp only at a; subst a)
    · exact ⟨hr, hl.congr rfl hw.1 hw.2, h0⟩
    · exact ⟨⟨hr.batch, hr.once, fun x hx => let ⟨y, hy, v⟩ := hr.homes x hx; ⟨y, List.mem_cons_of_mem _ hy, v⟩,
        fun h p hp e he hk => let ⟨y, hy, v⟩ := hr.keygen h p hp e he hk; ⟨y, List.mem_cons_of_mem _ hy, v⟩⟩,
        hl.congr rfl hw.1 hw.2, h0.1, h0.2.committee y hinj⟩
  | spawn h ro hedge c f =>
    have a : Leafs (fun a : Bool × St G => a.1 = false ∧ a.2 = t.st ∨ a.1 = true ∧ ∃ p0 : Proc G, p0.runs = [] ∧ p0.ready = [] ∧
        a.2 = { t.st.put h p0 with made := t.st.made + 1 }) (St.host k N (.spawn h ro hedge c f) t.st) := by
      simp only [St.host]
      split_ifs
      · exact leafs_map fun _ => .inr ⟨rfl, _, rfl, rfl, rfl⟩
      · exact leafs_pure (.inl ⟨rfl, rfl⟩)
    have hw : (World.move k N (partyQ pq) X u (.spawn h ro hedge c f) w).2.log = w.log ∧
        (((World.move k N (partyQ pq) X u (.spawn h ro hedge c f) w).1 = false ∧
          (World.move k N (partyQ pq) X u (.spawn h ro hedge c f) w).2.started = w.started) ∨
        ((World.move k N (partyQ pq) X u (.spawn h ro hedge c f) w).1 = true ∧
          (World.move k N (partyQ pq) X u (.spawn h ro hedge c f) w).2.started = update w.started h (w.made, ro))) := by
      simp only [World.move]
      split_ifs
      · unfold World.spawn
        split
        exacts [⟨rfl, .inr ⟨rfl, rfl⟩⟩, ⟨rfl, .inl ⟨rfl, rfl⟩⟩, ⟨rfl, .inl ⟨rfl, rfl⟩⟩]
      · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    rcases a.path hpath with ⟨a1, a2⟩ | ⟨a1, p0, a2, a4, a3⟩ <;> dsimp only at a1 <;> rcases hw.2 with ⟨v1, v2⟩ | ⟨v1, v2⟩
    · dsimp only at a2; subst a2; exact ⟨hr, hl.congr rfl hw.1 v2, h0⟩
    · rw [hz, a1] at v1; cases v1
    · rw [hz, a1] at v1; cases v1
    · dsimp only at a3; subst a3
      have hp : ∀ h₁ p₁, update t.st.procs h (some p0) h₁ = some p₁ → ∀ e ∈ p₁.runs, t.st.procs h₁ = some p₁ := by
        intro h₁ p₁ h1 e he
        by_cases c : h₁ = h
        · subst c; rw [update_self] at h1; cases h1; rw [a2] at he; cases he
        · rwa [update_of_ne c] at h1
      exact ⟨⟨fun h₁ p₁ h1 e he => hr.batch h₁ p₁ (hp h₁ p₁ h1 e he) e he, hr.once, hr.homes,
        fun h₁ p₁ h1 e he => hr.keygen h₁ p₁ (hp h₁ p₁ h1 e he) e he⟩, hl.spawn a2 rfl hw.1 v2 ht.numbered.1,
        fun h₁ p₁ h1 e he => h0.1 h₁ p₁ (hp h₁ p₁ h1 e he) e he,
        fun h₁ p₁ h1 => ⟨fun e he => (h0.2 h₁ p₁ (hp h₁ p₁ h1 e he)).1 e he, fun e he => by
          replace h1 : update t.st.procs h (some p0) h₁ = some p₁ := h1
          by_cases c : h₁ = h
          · subst c; rw [update_self] at h1; cases h1; rw [a4] at he; cases he
          · exact (h0.2 h₁ p₁ (by rwa [update_of_ne c] at h1)).2 e he⟩⟩
  | ask h x f c =>
    obtain ⟨hst, hlog⟩ := move_ask_log k N w u h x f c
    cases hp : t.st.procs h with
    | none =>
      have a : Leafs (fun a : Shown × St G => a.2 = t.st) (St.host k N (.ask h x f c) t.st) := by
        simp only [St.host, St.ask, hp]; exact leafs_pure rfl
      obtain rfl : s' = t.st := a.path hpath
      rcases hlog with ⟨-, v⟩ | ⟨v, -⟩
      · exact ⟨hr, hl.congr rfl v hst, h0⟩
      · exact absurd ((ht.procs h).1.2 hp) v
    | some p =>
      have a : AskPost t.st h p x res.1 s' := (ask_ends k N hp x f c).path hpath
      have z0 := And.intro (h0.1.ask hp a) (h0.2.ask hp a)
      rw [← hz] at a
      exact ⟨hr.ask hp a, hl.ask hp a hst (hlog.imp_right fun v => v.2), z0⟩
end Refine.MoulinMajorityFull
