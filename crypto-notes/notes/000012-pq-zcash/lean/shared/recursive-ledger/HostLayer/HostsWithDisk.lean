import HostLayer.SecondDiskRun
import HostLayer.LossesCarryUp
import HostLayer.LawfulDiskTheft
/-! Hosts with a disk, at the 16 settings. N1, V1: chain, archive, notes, flags, plan files; N2, V2: public words and pointers.
    N: the node with parts (any cap); V: without parts. Stolen disks are in every play unless MeetsOn says otherwise. -/
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion LedgerRules.Criterion.TwoOrders LedgerRules.SortingForm List
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
variable (s : Sw) (em : Bool) (cap : Option Nat) (mde : Mode)
theorem paramsQuad (cv) : Params (core symOps s.par (Sb s cv) fun _ => 0) = true := by dials s <;> cases cv <;> decide +kernel
theorem stateless_at {P Hs} (hP : P.Ok) (vt : P.vt = .empty) (pl : ∀ lt, PubLaw (symOps lt) P Hs) (law : ∀ lt, StrictTotal lt → ChainCircuits.Sound (symOps lt) P Hs) :
    ∀ D ∈ hosts P Hs em cap, Meets D mde .stateless := by
  simp only [hosts, mem_cons, not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl) <;> refine LedgerRules.Solo.meets fun lt _ _ _ _ t e => ?_
  · exact let ⟨_, L⟩ := n1_law hP Term (symOps lt); stateless_N L e knows_sym (pl lt) (virtPub_empty vt) hP (law lt t)
  · exact let ⟨_, L⟩ := n2_law hP Term (symOps lt); stateless_N L e knows_sym (pl lt) (virtPub_empty vt) hP (law lt t)
  · exact let ⟨_, L⟩ := v1_law hP Term (symOps lt); stateless_V L e knows_sym (pl lt) (virtPub_empty vt) hP (law lt t)
  · exact let ⟨_, L⟩ := v2_law hP Term (symOps lt); stateless_V L e knows_sym (pl lt) (virtPub_empty vt) hP (law lt t)
theorem params_hosts {P Hs} : ∀ D ∈ hosts P Hs em cap, Params (D Term symOps) = Params (core symOps P Hs fun _ => 0) := by
  simp only [hosts, mem_cons, not_mem_nil, or_false]; rintro _ (rfl | rfl | rfl | rfl) <;> rfl
/-- MET: stateless, hGap, hQuad and hQuad in the order with ends, both views, both disks, every order -/
theorem met_stateless : ∀ D ∈ hosts s.par (S1 s) em cap ++ hosts s.par (Sb s) em cap ++ hosts s.par (Sb s).ended em cap, Met D mde .stateless := fun D m =>
  (mem_append.1 m).elim (fun u => (mem_append.1 u).elim
    (fun q => ⟨(params_hosts em cap D q).trans (params s Term symOps), stateless_at em cap mde s.ok.ok s.ok.vt (fun _ => hGap_pub ..)
      (fun lt t => hGap_sound _ _ s.ok.ok _ (ord_of t) (numInj_sym lt) s.ok.lag) D q, has_disk s em cap false D m⟩)
    fun q => ⟨(params_hosts em cap D q).trans (paramsQuad s false), stateless_at em cap mde s.ok.ok s.ok.vt (fun _ => hQuad_pub ..)
      (fun lt t => hQuad_soundW s.ok.ok (s.quadOk false _).start (ord_of t) (numInj_sym lt) (split_plain _ _)) D q, has_disk s em cap false D m⟩)
    fun q => ⟨(params_hosts em cap D q).trans (paramsQuad s false), stateless_at em cap mde s.ok.ok s.ok.vt (fun _ => (hQuad_pub ..).ended)
      (fun _ t => (Nd.duties_end (s.quadOk false _) t).choose.toSound) D q, has_disk s em cap false D m⟩
/-- the node: 25 games with the private disk, 26 with the public one (refee: on fresh coins, or cap = none); all but sync are met -/
theorem node_hGap (g) (h : g ∉ [Game.delegAll, .order, .syncList, .agg]) : let A := (N1 s.par (S1 s) em cap).design; let B := (N2 s.par (S1 s) em cap).design
    (g ≠ .refee → Meets A mde g ∧ (g ≠ .sync → Met A mde g)) ∧ ((g = .refee → mde = .fresh ∨ cap = none) → Meets B mde g ∧ (g ≠ .sync → Met B mde g)) := by
  have k := host_node (R := s.rows) (em := em) (cap := cap) (mde := mde) s.ok.ok s.ok.toLive s.ok.lag g h
  have d := has_disk s em cap false
  have p := params s Term symOps
  exact ⟨fun u => ⟨(k.1 u).meets, fun v => met_of (p :) (k.1 u).meets (d _ (.head _)) (absurd · v)⟩,
    fun u => ⟨(k.2 u).meets, fun v => met_of (p :) (k.2 u).meets (d _ (.tail _ (.head _))) (absurd · v)⟩⟩
/-- class I, any words and hash, any lawful disk -/
theorem node_any (X : Fam (node s.par (S1 s) em cap)) {priv} (L : X.Law priv) (g : Game) (h : g.classI = true) :
    MeetsAll X.design mde g 0 (2 ^ 256) 1 fun W _ o E ms => (Nd.calls s.par s.two em s.rows cap g W o E (ms.map reM)).map fun a => .h a.1 a.2 :=
  (node_games s.ok.ok s.ok.toLive s.ok.lag X L).2.2 g h
/-- hQuad, the node, any lawful disk: 10 games under every order, 15 under orders with ends; refee on admitted plays -/
theorem node_hQuad (X : Fam (node s.par (Sb s) em cap)) {priv} (L : X.Law priv) :
    (∀ g ∈ .key :: .graft :: integrity, Meets X.design mde g) ∧ (∀ g ∈ Variants.fifteen, ∀ lt a r ms w, StrictTotal lt → Ends (symOps lt) →
      run (symEnv a r lt) (World.start (X.design Term (symOps lt))) ms = some w → win mde (symEnv a r lt) w g = false) ∧
    (mde = .fresh ∨ cap = none → MeetsOn priv X.design mde .refee) :=
  have h := s.quadOk false 16384
  ⟨fun g m => LedgerRules.Solo.meets fun lt a r ms w t => node_built h X L g (by revert m; cases g <;> decide) lt a r ms w t fun q => absurd q (by revert m; cases g <;> decide),
   fun g m lt a r ms w t en => node_built h X L g (by revert m; cases g <;> decide) lt a r ms w t fun _ => en,
   fun hc => meets_on X L (fun _ _ _ => cover_N em cap) (fun lt _ _ t => Variants.PrivateDiskNode.dutyN knows_sym (hQuad_pub ..) (virtPub_empty s.ok.vt) h.ok
     (hQuad_soundW h.ok h.start (ord_of t) (numInj_sym lt) (split_plain _ _))) (Nd.refeeQuad h.ok (nv s.ok) s.ok.lag hc)⟩
theorem openQuad (lt p) : Key.Open (symOps lt) s.par (Sb s).ended (Key.Pub p) := have k := Key.open_hGap lt p (nv s.ok) s.two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩
/-- hQuad in the order with ends, every order, any lawful disk: 24 games with parts, 25 without (agg) -/
theorem ended (g) (h : g ∉ [Game.delegAll, .order, .syncList, .refee, .sync]) :
    (∀ (X : Fam (node s.par (Sb s).ended em cap)) {priv}, X.Law priv → g ≠ .agg → Meets X.design mde g) ∧
    ∀ (X : Fam (DV s.par (Sb s).ended em)) {priv}, X.Law priv → Meets X.design mde g :=
  have n : g ≠ .sync := fun e => h (by subst e; decide)
  ⟨fun _ _ L u => LedgerRules.Solo.meets fun lt _ _ _ _ t => let ⟨_, L⟩ := L Term (symOps lt)
    theft_parts t s.ok.ok s.ok.toLive (openQuad s) (Nd.duties_end (s.quadOk false _) t) L (by revert h u; cases g <;> decide) (absurd · n),
   fun _ _ L => LedgerRules.Solo.meets fun lt _ _ _ _ t => let ⟨_, L⟩ := L Term (symOps lt)
    theft_bare t s.ok.ok s.ok.toLive (openQuad s) (by dials s <;> decide) (Nd.duties_end (s.quadOk false _) t) L (by revert h; cases g <;> decide) (absurd · n)⟩
/-- hGap without parts, any lawful disk: 26 games, agg among them; refee by bare_games -/
theorem bare_hGap (X : Fam (DV s.par (S1 s) em)) {priv} (L : X.Law priv) (g) (h : g ∉ [Game.delegAll, .order, .syncList, .refee]) : Meets X.design mde g :=
  LedgerRules.Solo.meets fun lt _ _ _ _ t => let ⟨_, L⟩ := L Term (symOps lt)
    have d := fun ok => duties_hGap (R := s.rows) (ok := ok) s.ok.ok s.ok.toLive s.ok.lag (ord_of t) (numInj_sym lt); have e := d fun _ _ => True
    theft_bare t s.ok.ok s.ok.toLive (fun lt p => Key.open_hGap lt p (nv s.ok) _ _) (Nat.le_add_right _ _) ⟨_, fun ok => (d ok).decl, e.prune, e.pub⟩ L h fun _ => e.sync
variable {em cap mde}
/-- without parts, any slot: a game of the diskless core carries to any lawful disk on admitted plays (public disk: all); class I on all plays -/
theorem bare_games {P Hs} (X : Fam (DV P Hs em)) {priv} (L : X.Law priv) {g} (hg : g ≠ .stateless) :
    (∀ lt a r ms w, adm priv ms → run (symEnv a r lt) (World.start (X.design Term (symOps lt))) ms = some w → win mde (symEnv a r lt) w g = true →
      ∃ v, run (symEnv a r lt) (World.start (DV P Hs em Term (symOps lt))) (ms.map reM) = some v ∧ win mde (symEnv a r lt) v g = true) ∧
    (priv = false → Meets (DV P Hs em) mde g → Meets X.design mde g) ∧ ∀ u v z calls, g.classI = true → MeetsAll (DV P Hs em) mde g u v z calls →
      MeetsAll X.design mde g u v z fun W _ o E ms => calls W o E (ms.map reM) :=
  have k := fun lt a r ms w ad e z => let ⟨_, L⟩ := L Term (symOps lt); win_down (E := symEnv a r lt) (ms := ms) (w := w) (mde := mde) L (cover_V em) hg ad e z
  ⟨k, fun p h => LedgerRules.Solo.meets fun lt a r ms w t e => Bool.eq_false_iff.2 fun z => let ⟨v, e, z⟩ := k lt a r ms w (p ▸ nofun) e z
    Bool.eq_false_iff.1 ((solo_iff).2 h lt a r _ v t e) z, fun _ _ _ _ q => meets_theft X L (fun _ _ _ => rfl) q⟩
/-- a disk wins nothing back: what the diskless node loses (order, delegAll, syncList, agg) on an admitted play stays lost -/
theorem still_lost {P Hs} (X : Fam (node P Hs em cap)) {priv} (L : X.Law priv) {g} (hg : g ∉ [Game.stateless, .reprove, .bump, .refork]) :
    (¬ MeetsOn priv (node P Hs em cap) mde g → ¬ Meets X.design mde g) ∧ (priv = false → ¬ Meets (node P Hs em cap) mde g → ¬ Meets X.design mde g) :=
  ⟨fun n h => n (on_up X L hg ((solo_iff).2 h)), fun p n h => by subst p; exact n (on_up X L hg ((solo_iff).2 h)).all.meets⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.met_stateless
#print axioms LedgerRules.HostCore.node_hGap
#print axioms LedgerRules.HostCore.node_any
#print axioms LedgerRules.HostCore.node_hQuad
#print axioms LedgerRules.HostCore.bare_games
#print axioms LedgerRules.HostCore.still_lost
#print axioms LedgerRules.HostCore.ended
#print axioms LedgerRules.HostCore.bare_hGap
