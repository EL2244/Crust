import Adaptive.TPass
import Adaptive.JSim
import Adaptive.JCoins
import Moulin.TTop
/-! The game with a clock and adaptive corruption on the code is covered by the model. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {w : World Lang.Store}
  {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {v : Nat} {Z : Size}
  {C : Clock} {T : Time} {c : CSt}

/-- The times agree, and the parties in the list of the clock are corrupted. -/
structure SyncA (x : Shade) (T : Time) (c : CS) : Prop where
  sync : Sync x.W0 x.s T c.1
  root : Rooted c.1
  corrupted : ∀ p, Honest x.W p → party p ∉ c.2
theorem Sync.claim {W : Num → Com} {s : Shadow} {p : Id} (hW : ∀ d, (W d).Fit) (h : Sync W s T c) (r : Rooted c) (hp : Honest W p)
    (n : ∀ P ∈ s.w.procs, P.who ≠ p) : Sync (corruption W p) s T c where
  now := h.now
  len := h.len
  procs := fun i j e => let ⟨P, y, X, a1, a2, a3, a4, a5, a6, a7⟩ := h.procs i j e
    ⟨P, y, X, a1, a2, a3, a4, a5, a6, honest_corruption.2 ⟨a7, n P (List.mem_of_getElem? a1)⟩⟩
  draws := fun d m => let ⟨P, a1, a2, a3⟩ := h.draws d m; ⟨P, a1, honest_corruption.2 ⟨a2, n P a1⟩, a3⟩
  acts := fun a m => by
    obtain ⟨q, a1, a2, a3⟩ := h.acts a m
    obtain ⟨d, d1, d2⟩ := r.2 a m
    obtain ⟨P, b1, b2, b3, -⟩ := h.draws d d1
    exact ⟨q, honest_corruption.2 ⟨a1, fun e => n P b1 (Blk.party_inj hW b2 hp (b3.trans (d2.trans (e ▸ a2))))⟩, a2, a3⟩
theorem calm_late (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) (y : Sync x.W0 x.s T c) (k : Calm x.W C T) : CalmA C.model z.U c := fun d t => by
  by_cases lt : d < 2 ^ 64
  · obtain ⟨e, rfl⟩ : ∃ e : Num, d = e.val := ⟨⟨d, lt⟩, rfl⟩
    have hN : (z.U.com e.val).N = (x.W e).N := (h.partySlots.com e).1.trans (h.kept.com e).1.symm
    have hb : (z.U.com e.val).b = (x.W e).b := by
      obtain ⟨g, hg, q⟩ := h.partySlots.typ
      rw [q, h.kept.like]
      exact (congrArg Com.b (comAt_val x.W0 e) :)
    have n : (((z.U.com e.val).parties.filter fun i => (z.U.com e.val).cor i ∨
        ∃ a, t ≤ a ∧ a < t + max C.model.per C.model.life ∧ ((e.val, i), a) ∈ c.acts).map Fin.val).Nodup :=
      List.Pairwise.map _ (fun _ _ k e => k (Fin.ext e)) (((List.nodup_finRange 128).filter _).filter _)
    have := n.length_le_of_subset (l₂ := (List.range (x.W e).N).filter fun i =>
        i ∈ (x.W e).bad ∨ ∃ a, t ≤ a ∧ a < t + max C.per C.life ∧ ((e, i), a) ∈ T.acts) fun j hj => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
      obtain ⟨a1, a2⟩ := List.mem_filter.1 hi
      refine List.mem_filter.2 ⟨List.mem_range.2 (hN ▸ of_decide_eq_true (List.mem_filter.1 a1).2), decide_eq_true ?_⟩
      rcases of_decide_eq_true a2 with g | ⟨a, g1, g2, g3⟩
      · exact .inl (of_decide_eq_true ((h.partySlots.cor e i).symm.trans g))
      · obtain ⟨p, p1, p2, p3⟩ := y.acts _ g3
        obtain ⟨e1, e2⟩ := (party_eq h0 p1.1 e i).1 p2
        exact .inr ⟨a, g1, g2, by rw [e1, e2]; exact p3⟩
    rw [List.length_map] at this
    exact Nat.lt_of_le_of_lt this (hb ▸ k e t)
  · refine Nat.lt_of_le_of_lt ?_ (window_nil z.U d 0 t)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun i _ g => decide_eq_true ((of_decide_eq_true g).imp id fun ⟨a, _, _, m⟩ => ?_)
    obtain ⟨p, -, p2, -⟩ := y.acts _ m
    exact absurd (lt_of_eq_of_lt (congrArg (·.1) p2) p.1.isLt) lt

theorem redTA_go {y : Timed XQ} (h : ∀ p ∈ y.cmd.bind x.s.w.actor, Honest x.W p) :
    redTA code room C E pad (x, T) (.base y) = (redTC code room C E pad x T y).map fun r => (.inl r.1, r.2) := if_pos h
theorem redTA_no {y : Timed XQ} (h : ¬ ∀ p ∈ y.cmd.bind x.s.w.actor, Honest x.W p) :
    redTA code room C E pad (x, T) (.base y) = .ret (.inl (.seen []), x, T) := if_neg h
/-- The play behind the clock. -/
noncomputable def playTA (Z : Size) (E : Env) (C : Clock) {α : Type} (S : CCA α) (c : CS) (z : ZA K) (b : BK) : PP (((α × CS) × ZA K) × BK) :=
  playA Z E (S.via (clkA C.model) c) z b
theorem playTA_bind {α β : Type} (S : CCA α) (f : α → CCA β) (c : CS) :
    playTA Z E C (S.bind f) c z b = (playTA Z E C S c z b).bind fun r => playTA Z E C (f r.1.1.1) r.1.1.2 r.1.2 r.2 := by
  unfold playTA; rw [via_bind, playA_bind]
theorem playTA_map {α β : Type} {S : CCA α} {c a c' z' b'} (h : Gives Ω (playTA Z E C S c z b) (((a, c'), z'), b')) (f : α → β) :
    Gives Ω (playTA Z E C (S.map f) c z b) (((f a, c'), z'), b') := by
  unfold Prog.map; rw [playTA_bind]; exact h.bind rfl
theorem playTA_ret {α : Type} (a : α) (c : CS) : playTA Z E C (.ret a) c z b = .ret (((a, c), z), b) := rfl
theorem playTA_coin {α β : Type} (d : Dist β) (k : β → CCA α) (c : CS) : playTA Z E C (.coin d k) c z b = .coin d fun y => playTA Z E C (k y) c z b := rfl
/-- G keeps the time tm and a record rc, which f renews at each command that reaches the world. -/
structure Clocked (C : Clock) {θ τ : Type} (G : Over (Timed XQ) Lang.Store θ) (tm : θ → Time) (rc : θ → τ)
    (f : World Lang.Store → τ → Cmd XQ → Threshold.Ans × World Lang.Store → τ) : Prop where
  cmd : G.cmd = Timed.cmd
  inn : ∀ w s t, G.inn w s t = inner C w (tm s) t
  time : ∀ w s t r, tm (G.post w s t r) = later C w (tm s) r.2.procs.length t
  note : ∀ w s t r, rc (G.post w s t r) = (inner C w (tm s) t).elim (rc s) fun q => f w (rc s) q r
theorem clocked_overT : Clocked C (overT C) id (fun _ => ()) fun _ _ _ _ => () := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
section
variable (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {θ τ : Type} {G : Over (Timed XQ) Lang.Store θ}
  {tm : θ → Time} {rc : θ → τ} {f I} (hG : Clocked C G tm rc f) (hI : Beside code room Rep E pad Ω Z.lim f I)
include hR hE hp hG hI
theorem followsT (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) {l s} (y : SyncA x (tm s) (c, l)) (i : I x.W0 w (rc s) x.s z.s) (t : Timed XQ)
    (hc : ∀ p ∈ t.cmd.bind w.actor, Honest x.W p) {u' : Lim} {v'} (hu : u'.le Z.lim) (hv : v' ≤ Z.u) (u0 : u.le u') (v0 : v ≤ v')
    (hq : ∀ q, G.inn w s t = some q → (u.add q).le u' ∧ v + q.isFirst ≤ v') :
    ∃ a w' s₁ s' m c' z' b' gs' fs', let x' : Shade := { x with s := s', acts := m }
      Gives Ω (G.step (stepP code x.W E pad) (w, s) t) (a, w', s₁) ∧
      Gives Ω (playTA Z E C (redTC code room C E pad x (tm s) t) (c, l) z b) ((((a, x', tm s₁), c', l), z'), b') ∧
      RelA code Rep E pad Ω w' x' h0 z' b' gs' fs' u' v' ∧ SyncA x' (tm s₁) (c', l) ∧ I x.W0 w' (rc s₁) s' z'.s := by
  have sh := h.rel.shadow.2.2.2
  obtain ⟨e1, e2⟩ := time_shadow (C := C) sh (tm s) t
  have ln : x.s.w.procs.length = w.procs.length := by rw [sh, List.length_map]
  rw [hG.inn] at hq
  simp only [Over.step, hG.inn, redTC, e1, e2]
  cases e : inner C w (tm s) t with
  | none =>
    have k := sync_idle y.sync (e1.trans e)
    simp only [e2, ln, ← hG.time w s t (.seen [], w)] at k ⊢
    refine ⟨.seen [], w, _, x.s, x.acts, _, z, b, gs, fs, rfl, ?_, h.more u0 v0, ⟨k, y.root, y.corrupted⟩, by rw [hG.note, e]; exact i⟩
    unfold playTA
    rw [via, clkA, if_neg (show ¬ Struck (c, l) (.tick _) from id)]; rfl
  | some q =>
    obtain ⟨q', c1, c2, -⟩ := (overT C).alike w (tm s) t q e
    have hc' : ∀ p ∈ w.actor q, Honest x.W p := by
      rw [show t.cmd = some q' from c1, Option.bind_some, c2] at hc; exact hc
    have k := hq q e
    have lu : (u.add q).le Z.lim := by simp only [Lim.le] at *; omega
    obtain ⟨a, w', s', z', b₁, b', gs', fs', g1, g2, h', g3, g4, r'⟩ := followsC (Z := Z) hR hE hp h q hc' lu (by omega)
    obtain ⟨st, s1, s2⟩ := red_thru (code := code) (room := room) (U := setupOf x.W0) (E := E) (pad := pad) h0 y.sync (e1.trans e)
    rw [redC, upA_map] at g2
    obtain ⟨c', p1, p2, p3, p4⟩ := passA (D := C.model) (l := l) (p := fun r c' => Keeps2 x.W0 C x.s (tm s) t st (r.1, r.2.s) c') (Thru.map s2)
      (LazyTools.asks_map (red_clear y.sync q fun p m => y.corrupted p (hc' p (actor_shadow sh q ▸ m))) _) (List.prefix_refl _) g2
    have y' := p2.1 (p2.2.elim (fun s => (p4 (LazyTools.asks_map (s1 s) _) (y.sync.len.2.2.trans h.rel.size.2.2.symm)).trans h'.rel.size.2.2) id)
    have et : tm (G.post w s t (a, w')) = later C w (tm s) s'.w.procs.length t := by
      rw [hG.time, show s'.w.procs = _ from h'.rel.shadow.2.2.2, List.length_map]
    rw [← upA_map] at p1
    simp only [e2] at y'
    exact ⟨a, w', _, s', _, c', z', b', gs', fs', g1.map _, et ▸ playTA_map p1 _, h'.more k.1 k.2, ⟨et ▸ y', p3 y.root, y.corrupted⟩,
      by rw [hG.note, e]; exact hI.step h.rel i lu g3 g4 r'⟩

attribute [local irreducible] stepP redTC redF playTA belowA in
theorem sim_timeA (hB : Blind Rep) {α : Type} (F : α × State Lang.Store θ → Rat) (F' : (((α × Shade × Time) × CS) × ZA K) × BK → Rat)
    (hf : ∀ a w s x c h0 z b gs fs u v, RelA code Rep E pad Ω w x h0 z b gs fs u v → SyncA x (tm s) c → I x.W0 w (rc s) x.s z.s →
      F (a, x.W, w, s) ≤ F' ((((a, x, tm s), c), z), b))
    (A : AdvA (Timed XQ) α) : ∀ w s x c l h0 z b gs fs u v, RelA code Rep E pad Ω w x h0 z b gs fs u v → SyncA x (tm s) (c, l) →
    I x.W0 w (rc s) x.s z.s → ∀ n k r g m, A.Budget (G.cost Cmd.isCall 1) n → A.Budget (G.cost Cmd.isMake 0) k → A.Budget (G.cost Cmd.isKeyRun 0) r →
    A.Budget (G.cost Cmd.isKeygen 0) g → A.Budget (G.cost Cmd.isFirst 0) m → u.n + n ≤ Z.n → u.k + k ≤ Z.k → u.r + r ≤ Z.r → u.g + g ≤ Z.g → v + m ≤ Z.u →
    (under Ω (A.via (G.adaptive fun W => stepP code W E pad) (x.W, w, s))).E F ≤
      (under Ω (playTA Z E C (A.via (redTA code room C E pad) (x, tm s)) (c, l) z b)).E F' := by
  induction A with
  | ret a =>
    intro w s x c l h0 z b gs fs u v h y i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [via, via, playTA_ret, under_ret, under_ret]
    exact hf a w s x _ h0 z b gs fs u v h y i
  | coin d S ih =>
    intro w s x c l h0 z b gs fs u v h y i n k r g m h1 h2 h3 h4 h5 l1 l2 l3 l4 l5
    rw [via, via, playTA_coin, under_coin, under_coin]
    exact E_mono_supp fun a ha => ih a w s x c l h0 z b gs fs u v h y i n k r g m (h1 a ha) (h2 a ha) (h3 a ha) (h4 a ha) (h5 a ha) l1 l2 l3 l4 l5
  | ask t S ih =>
    intro w s x c l h0 z b gs fs u v h y i n k r g m h1 h2 h3 h4 h5 l1 l2 l3 l4 l5
    have a1 := h1.1; have a2 := h2.1; have a3 := h3.1; have a4 := h4.1; have a5 := h5.1
    have go := fun a w s x c l h0 z b gs fs u v h y i =>
      ih a w s x c l h0 z b gs fs u v h y i _ _ _ _ _ (h1.2 a) (h2.2 a) (h3.2 a) (h4.2 a) (h5.2 a)
    have idle := go (.inl (.seen [])) w s x c l h0 z b gs fs u v h y i (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [via, via, playTA_bind, under_bind, under_bind]
    cases t with
    | base t =>
      have ea : x.s.w.actor (Q := XQ) = w.actor := funext (actor_shadow h.rel.shadow.2.2.2)
      by_cases hc : ∀ p ∈ t.cmd.bind w.actor, Honest x.W p
      · obtain ⟨a, w', s₁, s', j, c', z', b', gs', fs', g1, g2, h', y', i'⟩ := followsT hR hE hp hG hI h y i t hc
          (u' := ⟨u.n + G.cost Cmd.isCall 1 (.base t), u.k + G.cost Cmd.isMake 0 (.base t), u.r + G.cost Cmd.isKeyRun 0 (.base t),
            u.g + G.cost Cmd.isKeygen 0 (.base t)⟩) (v' := v + G.cost Cmd.isFirst 0 (.base t))
          (by simp only [Lim.le, Size.lim]; omega) (by omega) (by simp only [Lim.le]; omega) (by omega) fun q e => by
            obtain ⟨q', c1, -, -, c2, c3, c4, c5, c6⟩ := G.alike w s t q e
            simp only [Over.cost, Adaptive.cost, c1, Option.map_some, Option.getD_some, c2, c3, c4, c5, c6, Lim.le, Lim.add, Nat.le_refl, and_self]
        rw [Over.go (G := G) (c := t) (y := w) (hG.cmd ▸ hc), redTA_go (ea ▸ hc), gives_under (g1.map _), gives_under (playTA_map g2 _)]
        exact go (.inl a) w' s₁ { x with s := s', acts := j } c' l h0 z' b' gs' fs' _ _ h' y' i' (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) (by omega)
      · rw [show G.adaptive (fun W => stepP code W E pad) (x.W, w, s) (.base t) = _ from if_neg (hG.cmd ▸ hc), redTA_no (ea ▸ hc), playTA_ret,
          under_ret, under_ret]
        exact idle
    | corrupt p =>
      by_cases hc : Corruptible x.W p
      · obtain ⟨x', h0', z', b', g1, e1, e2, h', o⟩ := followsF (Z := Z) hB h hc
        obtain ⟨l', hl, g2⟩ : ∃ l', (∀ q ∈ l', q ∈ party p :: l) ∧
            Gives Ω (playTA Z E C (belowA (redF code E pad x p)) (c, l) z b) ((((.inr (w.loot p), x'), c, l'), z'), b') := by
          unfold playTA; exact passF hc g1
        have ys : Sync x.W0 (x.s.shed p) (tm s) c := y.sync.same (shed_rest ..).2.1 rfl rfl
        have p0 := h.kept.sub p hc.1
        rw [Over.corrupted hc, under_ret, redTA, gives_under (playTA_map g2 _), ← e1]
        refine go _ _ s x' c _ h0' z' b' gs fs u v h' ⟨?_, y.root, fun q a m => ?_⟩ ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
        · rcases o with ⟨o1, -⟩ | ⟨o1, o2, -⟩ <;> rw [o1, e2]
          · exact ys
          · refine ys.claim h0 y.root p0 fun P m => ?_
            rw [← e2, h'.rel.shadow.2.2.2] at m
            obtain ⟨Q, m', rfl⟩ := List.mem_map.1 m
            exact (h'.kept.bare p o2).2.2 Q m'
        · rw [e1, honest_corruption] at a
          exact (List.mem_cons.1 (hl _ m)).elim (fun e => a.2 (Blk.party_inj h.kept.fit a.1 hc.1 e)) (y.corrupted q a.1)
        · rcases o with ⟨o1, o2⟩ | ⟨o1, o2, o3⟩
          · rw [o1, o2, e2]; exact hI.shed i
          · rw [o1, o3, e2]; exact hI.corruption (hI.shed i) p0 o2 (h'.kept.bare p o2).2.1 (h'.kept.bare p o2).2.2
      · rw [Over.held hc, redTA, redF_held hc, belowA, under_ret]
        exact Rat.le_trans idle (le_of_eq' (by rw [Prog.map, Prog.bind, playTA_ret, under_ret]))
end
end Threshold.Moulin
