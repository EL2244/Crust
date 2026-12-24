import LedgerRules.VerdictMining
import LedgerRules.VerdictProveJob
import LedgerRules.VerdictLiftMerge
import LedgerRules.SimulationFollowsLeak
/-! On passive, fair plays with no twin blocks (pend = false), the ledger at the design's leak gives the recursive design's verdict at every step. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s : CoreLeakView.S} {τ : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
theorem simL_start : SimL g (World.start (cD lt P two Kc)) {} := by
  refine ⟨fun a n e => ?_, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩, ⟨fun a l p e => ?_, fun a b n m p q _ => ?_, fun a b n m p q _ => ?_⟩, fun u _ => nofun⟩
  · cases a <;> cases e; rfl
  · obtain rfl : a = 0 := Nat.lt_one_iff.1 l
    cases e
  all_goals cases a <;> cases p; cases b <;> cases q; rfl
/-- what one event does to verdicts, blocks and plan epochs -/
theorem low_step (s : CoreLeakView.S) (e : Ev) : (∃ k, (CoreLeakView.lowerEv g s e).ok = k :: s.ok) ∧ s.t.nodes <+: (CoreLeakView.lowerEv g s e).t.nodes ∧
    ∀ a ∈ (CoreLeakView.lowerEv g s e).aux, a ∈ s.aux ∨ ∃ t, a.xp = (CoreLeakView.ht s t - 1) / g.E := by
  have p : ∀ (u : CoreLeakView.S) k x n e o, u.ok = s.ok → s.t.nodes <+: u.t.nodes → u.aux = s.aux → (∃ j, (CoreLeakView.put? u k x n e o).ok = j :: s.ok) ∧
      s.t.nodes <+: (CoreLeakView.put? u k x n e o).t.nodes ∧ ∀ a ∈ (CoreLeakView.put? u k x n e o).aux, a ∈ s.aux ∨ ∃ t, a.xp = (CoreLeakView.ht s t - 1) / g.E :=
    fun u k x n e o a b d => by unfold CoreLeakView.put?; split <;> exact ⟨⟨o, congrArg _ a⟩, b, fun _ m => .inl (d ▸ m)⟩
  cases e <;> simp only [CoreLeakView.lowerEv] <;> (repeat' split) <;> first
    | exact ⟨⟨_, rfl⟩, List.prefix_refl _, fun _ => .inl⟩ | exact ⟨⟨_, rfl⟩, List.prefix_append .., fun _ => .inl⟩
    | exact p _ _ _ _ _ _ rfl (List.prefix_refl _) rfl | exact p _ _ _ _ _ _ rfl (List.prefix_append ..) rfl
    | exact ⟨⟨_, rfl⟩, List.prefix_refl _, fun _ m => (List.mem_append.1 m).imp_right fun m => ⟨_, congrArg CoreLeakView.Aux.xp (List.mem_singleton.1 m)⟩⟩
theorem agrees_cons {e} (ev : v.ev = e :: w.ev) (a : CoreLeakView.agrees g w.ev.reverse = true) (k : Vd g (CoreLeakView.run g w.ev.reverse) e) :
    CoreLeakView.agrees g v.ev.reverse = true := by
  obtain ⟨j, q⟩ := (low_step (g := g) (CoreLeakView.run g w.ev.reverse) e).1
  unfold CoreLeakView.agrees at a ⊢; unfold Vd at k
  rw [run_cons ev, q, ev, List.reverse_cons, List.reverse_cons, List.zip_append (by simp [ok_len]), List.all_append, a]
  rw [q] at k
  cases e with
  | block _ _ _ _ _ h => cases h; rfl; simpa using k _ rfl
  | _ => first | rfl | simpa using k _ rfl
theorem noTwin_pre {x y : List Ev} (p : x <+: y) (h : noTwin (CoreLeakView.run g y) = true) : noTwin (CoreLeakView.run g x) = true := by
  obtain ⟨z, rfl⟩ := p
  have : ∀ s : CoreLeakView.S, s.t.nodes <+: (z.foldl (CoreLeakView.lowerEv g) s).t.nodes := by
    clear h; induction z with
    | nil => exact fun _ => List.prefix_refl _
    | cons e _ ih => exact fun s => (low_step s e).2.1.trans (ih _)
  rw [CoreLeakView.run, List.foldl_append] at h
  exact decide_eq_true ((of_decide_eq_true h).sublist (this _).sublist.tail)
local macro "steps " h:ident : tactic => `(tactic| (simp only [step] at $h:ident; repeat' first
  | (replace $h := bind_some $h; obtain ⟨_, -, $h:ident⟩ := $h) | split at $h:ident))
theorem step_packs {E m} (h : step E w m = some v) (pa : pasv v.ev = true) :
    (∃ a t op l, m = .agg a t op l) ∨ ∀ k, some k ∈ v.packs → some k ∈ w.packs ∨ k.plan.isSome = true := by
  cases m with
  | agg => exact .inl ⟨_, _, _, _, rfl⟩
  | plan | join =>
    steps h <;> cases h <;> refine .inr fun k m => .inl ?_ <;> try exact m
    all_goals
      generalize hw : List.foldl _ _ _ = w1 at m
      obtain ⟨ns, rfl⟩ := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
      exact m
  | prove =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    obtain ⟨_, _, h⟩ := bind_some h
    cases h
    refine .inr fun k m => (List.mem_append.1 m).imp_right fun m => ?_
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 (List.mem_singleton.1 m).symm
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    cases e; rfl
  | serve =>
    replace h := bind_some h; obtain ⟨⟨_, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    exact .inr fun k m => (List.mem_append.1 m).imp_right fun m => by cases q <;> cases List.mem_singleton.1 m
  | mine =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h <;> cases h
    · exact .inr fun _ => .inl
    · exact .inr fun _ m => .inl ((addBlock_eq ‹_›).1.packs ▸ m)
  | forge => steps h; cases h; unfold addBlock at pa; split at pa <;> simp [pasv, World.emit] at pa
  | offer => steps h; cases h; simp [pasv, World.emit] at pa
  | answer | deliver => steps h <;> cases h <;> simp [pasv, World.emit] at pa
  | _ => steps h <;> cases h <;> refine .inr fun _ m => .inl ?_ <;> simp only [World.emit] at m <;> (repeat' split at m) <;> exact m
theorem plan_cap {E p d tip q tape} (h : step E w (.plan p d tip q tape) = some v) (f : fair .any v = true) :
    q.len ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32 := by
  simp only [fair, fair0, Bool.and_eq_true, List.all_eq_true] at f
  steps h <;> cases h <;> (have := f.1.1 _ (.head _); simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact ⟨this.1.1.2, this.1.2⟩)
theorem once_agg {E a t op l} (h : step E w (.agg a t op l) = some v) (o : onces g v.ev = true) : onceLift (CoreLeakView.run g w.ev.reverse) (.agg 0 0 0 op l false) = true := by
  obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h
  have := (Bool.and_eq_true_iff.1 o).1; cases op <;> exact this
theorem onces_suf : ∀ {x y : List Ev}, y <:+ x → onces g x = true → onces g y = true
  | _, _, ⟨[], rfl⟩, h => h
  | _, _, ⟨_ :: z, rfl⟩, h => onces_suf ⟨z, rfl⟩ (Bool.and_eq_true_iff.1 h).2
/-- every passive move: the verdict, and under noTwin Obey and SimL -/
theorem v_step (c : Cv accts roles g w s τ G) (cl : Clean word w) (pk : Pk w) {m} (hp : P.pend = false ∨ ∀ a t op l, m = .agg a t op l → onceLift s (.agg 0 0 0 op l false) = true) (h : step EE w m = some v)
    (pa : pasv v.ev = true) (cap : ∀ p d tip q tape, m = .plan p d tip q tape → q.len ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32) :
    Out g w s τ m v ∧ Pk v := by
  rcases step_packs h pa with ⟨_, _, _, _, rfl⟩ | k
  · exact c.v_agg cl pk (hp.imp_right fun f => f _ _ _ _ rfl) h
  refine ⟨?_, fun y m => (k y m).elim (pk y) fun e => ?_⟩
  · cases m with
    | plan => exact c.v_plan h (cap _ _ _ _ _ rfl)
    | join => exact c.v_join h
    | press => exact c.v_press h
    | prove => exact v_prove c h
    | job => exact v_job c h
    | send => exact c.v_send h
    | agg => exact (c.v_agg cl pk (hp.imp_right fun f => f _ _ _ _ rfl) h).1
    | ask => exact c.v_ask h
    | serve => exact c.v_serve h
    | mine => exact v_mine c pk h
    | credit => exact c.v_credit h
    | reveal => exact c.v_reveal h
    | nop => exact c.v_nop h
    | part => cases h
    | forge => steps h; cases h; unfold addBlock at pa; split at pa <;> simp [pasv, World.emit] at pa
    | _ => steps h <;> cases h <;> simp [pasv, World.emit] at pa
  · obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, p, _⟩ := ((step_ok c.inv h).inv.pack y m).made r e
    obtain ⟨z, p, q⟩ := Option.map_eq_some_iff.1 p
    obtain ⟨_, _, _, _, _, _, u, _⟩ := Key.prove_inv p
    rw [show ents y = _ from (congrArg Prod.fst q).symm.trans u]
    exact ⟨List.pairwise_singleton .., by simp⟩
theorem Cv.ht (c : Cv accts roles g w s τ G) (t) : CoreLeakView.ht s t < 2 ^ 62 := by
  cases e : w.nodes[t]? with
  | none => rw [CoreLeakView.ht, Tab.node, List.getElem?_eq_none (c.sim.k.len.2.2 ▸ List.getElem?_eq_none_iff.1 e)]; decide
  | some n =>
    have := (c.node e).2.2; have := Nat.pow_le_pow_right (n := 2) (by decide) c.d.ok.d.2
    omega
variable (accts roles g) in
/-- all that holds after a play -/
structure Ran (ms : List (Move (cD lt P two Kc))) (w : World (cD lt P two Kc)) : Prop where
  obeys : Obeys EE g ms
  fol : Fol accts roles g w
  cv : Cv accts roles g w (CoreLeakView.run g w.ev.reverse) (tauOf g w.ev) (ghost EE ms)
  cl : Clean word w
  pk : Pk w
variable (d : DialOk g P) (dl : Dials g lt P two Kc)
include d dl
/-- When pend = false or onces holds on the play, the ledger at the design's leak gives the recursive design's verdict on every passive, fair play with no twin blocks. -/
theorem tally_gives_verdict {ms mde} (hp : P.pend = false ∨ onces g w.ev = true) (r : run EE (World.start _) ms = some w) (p : pasv w.ev = true) (f : fair mde w = true)
    (nt : noTwin (CoreLeakView.run g w.ev.reverse) = true) : Ran accts roles g ms w := by
  have mk : ∀ {ms} {w : World (cD lt P two Kc)}, run EE (World.start _) ms = some w → pasv w.ev = true ∧ fair .any w = true → Obeys EE g ms →
      SimL g w (CoreLeakView.run g w.ev.reverse) → (∀ a ∈ (CoreLeakView.run g w.ev.reverse).aux, a.xp < 2 ^ 62) → Pk w → Ran accts roles g ms w := fun r p o l x k =>
    have fo := sim_run d r p.1 p.2 o
    have c : Cv .. := ⟨d, dl, run_inv r, fo.sim, uq fo.sim.p d ⟨_, r⟩ p.1, pasv_tape p.1, dl.young p.2, x, l, (got_nil fo.sim.p rfl p.1).1⟩
    ⟨o, fo, c, run_clean (knows_sym.duty (hGap_pub two Kc) (virtPub_empty d.lay.2.2) d.ok c.law.toSound) r fun _ _ => trivial, k⟩
  replace p := And.intro p (fair_any f); clear f
  rw [← ms.reverse_reverse] at r ⊢
  generalize ms.reverse = l at r ⊢
  induction l generalizing w with
  | nil => cases r; exact mk rfl p (fun a _ _ _ _ e => by cases a <;> cases e) simL_start nofun nofun
  | cons m a ih =>
    rw [List.reverse_cons] at r ⊢
    have r0 := r
    unfold run at r0; rw [List.foldlM_append] at r0
    obtain ⟨u, ra, st⟩ := bind_some r0
    replace st : step EE u m = some w := by simpa using st
    have le := (step_ok (run_inv ra) st).le
    have I := ih (hp.imp_right (onces_suf le.ev)) (noTwin_pre (List.reverse_prefix.2 le.ev) nt) (back le p) ra
    obtain ⟨⟨e, ev, vd, k⟩, pk⟩ := v_step I.cv I.cl I.pk (hp.imp_right fun o _ _ _ _ q => once_agg (q ▸ st) o) st p.1 fun _ _ _ _ _ q => plan_cap (q ▸ st) p.2
    rw [← run_cons ev] at k
    have ob := And.intro (k nt).1 (agrees_cons ev I.fol.agr vd)
    obtain ⟨τ', _, _, _, _, _, x, _⟩ := post_all ⟨d, ⟨_, ra⟩, rfl, I.cv.sim, I.cv.uq, st, p, ob⟩
    refine mk r p (fun a' m' b u' v' q ra' st' => ?_) ((k nt).2 τ' x) (fun y my => ?_) pk
    · rcases List.eq_nil_or_concat b with rfl | ⟨b, z, rfl⟩
      · obtain ⟨rfl, q'⟩ := List.append_inj' q rfl
        cases q'; cases (show run EE _ _ = _ from ra).symm.trans ra'; cases st.symm.trans st'; exact ob
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at q
        exact I.obeys a' m' b u' v' (List.append_inj' q rfl).1 ra' st'
    · rw [run_cons ev] at my
      refine ((low_step _ e).2.2 y my).elim (I.cv.xp y) fun ⟨t, q⟩ => ?_
      have := I.cv.ht t; have := Nat.div_le_self (CoreLeakView.ht (CoreLeakView.run g u.ev.reverse) t - 1) g.E
      omega
/-- the verdict of one more passive move within the caps, whatever state it leads to -/
theorem verdict_next {ms mde m} (hp : P.pend = false ∨ onces g v.ev = true) (r : run EE (World.start _) ms = some w) (f : fair mde w = true) (nt : noTwin (CoreLeakView.run g w.ev.reverse) = true)
    (h : step EE w m = some v) (pa : pasv v.ev = true)
    (cap : ∀ p d tip q tape, m = .plan p d tip q tape → q.len ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32) :
    CoreLeakView.agrees g v.ev.reverse = true := by
  have I := tally_gives_verdict d dl (hp.imp_right (onces_suf (step_ok (run_inv r) h).le.ev)) r (List.all_eq_true.2 fun e m => List.all_eq_true.1 pa e ((step_ok (run_inv r) h).le.ev.subset m)) f nt
  obtain ⟨⟨e, ev, vd, _⟩, _⟩ := v_step I.cv I.cl I.pk (hp.imp_right fun o _ _ _ _ q => once_agg (q ▸ h) o) h pa cap
  exact agrees_cons ev I.fol.agr vd
/-- the verdict on a stranger's or a miner's move -/
theorem verdict_pub {ms m e} (hp : P.pend = false ∨ onces g v.ev = true) (r : run EE (World.start _) ms = some w) (h : step EE w m = some v) (ev : v.ev = e :: w.ev)
    (f : fair .any w = true) (p : pasv w.ev = true) (nt : noTwin (CoreLeakView.run g w.ev.reverse) = true)
    (k : (∃ a t op l, m = .agg a t op l) ∨ ∃ t l, m = .mine t l) : Vd g (CoreLeakView.run g w.ev.reverse) e := by
  have I := tally_gives_verdict d dl (hp.imp_right (onces_suf (step_ok (run_inv r) h).le.ev)) r p f nt
  obtain ⟨_, q, vd⟩ : ∃ e, v.ev = e :: w.ev ∧ Vd g (CoreLeakView.run g w.ev.reverse) e := by
    rcases k with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact (I.cv.v_agg I.cl I.pk (hp.imp_right (once_agg h)) h).1.imp fun _ x => And.intro x.1 x.2.1
    · exact (v_mine I.cv I.pk h).imp fun _ x => And.intro x.1 x.2.1
  cases ev.symm.trans q; exact vd
omit dl in
theorem lv (hp : P.pend = false) (dl : ∀ lt, StrictTotal lt → Dials g lt P two Kc) (lt accts roles ms) (u : World (cD lt P two Kc)) (m v e) (o : StrictTotal lt)
    (r : run (symEnv accts roles lt) (World.start _) ms = some u) (h : step (symEnv accts roles lt) u m = some v)
    (ev : v.ev = e :: u.ev) (f : fair .any u = true) (p : pasv u.ev = true) (nt : ∀ y, y <:+ u.ev → noTwin (CoreLeakView.run g y.reverse) = true)
    (k : (∃ a t op l, m = .agg a t op l) ∨ ∃ t l, m = .mine t l) : Vd g (CoreLeakView.run g u.ev.reverse) e :=
  verdict_pub d (dl lt o) (.inl hp) r h ev f p (nt _ (List.suffix_refl _)) k
end LedgerRules.Priv.DeliverySim
#print axioms LedgerRules.Priv.DeliverySim.tally_gives_verdict
#print axioms LedgerRules.Priv.DeliverySim.lv
