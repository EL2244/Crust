import MoulinMajority.Sessions.Proof.Begin
open Common Common.Hop Common.Threshold MoulinMajority.Threshold
noncomputable section
namespace MoulinMajority.Sessions
open Classical Finset Function Moulin.Proof MoulinMajority.Linking.Mch
open Common (Layer Game Gains Nothing onBelow)
open Common.Hop (tools)
open Shared.Games
open Common hiding put put_self put_ne
open MoulinMajority.Approvals (Does pubs)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
set_option exponentiation.threshold 6000
variable {G : Setup} {V α : Type} {Y : Type} {D : Form G V Y} {g : Fix G} {did did' : MoulinMajority.Party G → Request (types G V) → Prop} {a : ℕ}
  {recs : Shares G} {mem : MoulinMajority.Party G → ℕ → Memory G} {I : Ideal G} {B : Books D} {z : GameState G} {i : MoulinMajority.Party G} {n : ℕ}

theorem step_sim (hG : G.Ok) (h : Rel did (a + 1) recs mem I B z) (hi : i ∉ G.corrupt) (k x) (up' : ∀ j r, did j r → did' j r)
    (now : ∀ r, x = .inl (.sign r) → did' i r) : Sim ((coinLaw G).bind fun v => lefts g i n (step D.level i (mine recs i) v (mem i n) k x) I)
      (rights g (answer B i n k x) z) (Now did' a recs mem i n) := by
  have h₀ := h.mono up' (Nat.le_succ a)
  have idle' {L : Coins G → Code G (Out G × Memory G)} {R} (l : ∀ v, L v = idle (mem i n)) (r : R = pure ((.quiet, 0), B)) :
      Sim ((coinLaw G).bind fun v => lefts g i n (L v) I) (rights g R z) (Now did' a recs mem i n) :=
    sim_coins fun v => by rw [l, r]; exact sim_idle h₀
  rcases h.party i n with ⟨e, mm⟩ | ⟨b, e, P⟩
  · have nb : (mem i n).batch = none := by rw [mm]
    rcases k with _ | k <;> rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | ⟨S, key, K⟩ | _) | _) | _ | _
    all_goals first
      | (refine idle' (fun v => ?_) ?_ <;> (simp only [step, answer, nb, e]; done))
      | (refine idle' (fun v => ?_) ?_ <;> first | (simp only [answer, e]; done) | (simp only [step]; unfold begin; refine if_neg fun u => ?_; cases u.2.2.1; done))
      | (refine sim_coins fun v => ?_; simp only [step, answer, e]; exact begin_sim hG (h.mono up' le_rfl) e hi rfl)
  obtain ⟨p₁, p₂, ⟨S₀, key, K₀, bt, mk⟩, y, y', root, T, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, live, ph⟩ := id P
  rcases x with x | ⟨r, handed, tags⟩ | _
  · rcases k with _ | k <;> rcases x with _ | _ | ⟨hd, S, msg, _ | ts⟩ | _ | t | _
    any_goals (refine idle' (fun v => ?_) ?_ <;> (simp only [step, answer, q₁, e]; done))
    · exact idle' (fun v => by simp only [step]; unfold begin; exact if_neg fun u => by rw [q₁] at u; cases u.1)
        (by rcases t with _ | _ | _ <;> simp only [answer, e])
    obtain ⟨S', K', at'⟩ : ∃ S' K', b.t.afterCommit = .batch S' key K' := by rw [bt]; rcases K₀ with ⟨K, _ | k, w⟩ <;> exact ⟨_, _, rfl⟩
    rcases ph 0 with ⟨v₁, v₂⟩ | ⟨x, p, x', v₁, v₂, v₃, v₄⟩
    · exact idle' (fun v => by simp only [step, q₁, v₁]; rfl) (by simp only [answer, e, v₂])
    refine sim_coins fun v => ?_
    simp only [step, answer, q₁, e, v₁, v₂, at', q₇, Option.elim_some]
    refine sign_sim hG h e P q₂ v₁ v₂ v₃ v₄ at' rfl ?_ up' (now _ rfl)
    rcases ph (k + 1) with ⟨u₁, u₂⟩ | ⟨_, _, _, u₁, u₂, -⟩ <;> simp [u₁, u₂]
  · by_cases q : r.request.1 = []
    swap; · exact idle' (fun v => by simp only [step, q₁]; exact if_pos q) (by simp only [answer, e]; exact if_pos q)
    rcases ph k with ⟨v₁, v₂⟩ | ⟨x, p, x', v₁, v₂, v₃, v₄⟩
    · by_cases k0 : k = 0
      swap; · exact idle' (fun v => by simp only [step, q₁, v₁, if_neg k0, ite_self]) (by simp only [answer, e, v₂, k0, false_and, if_false, ite_self])
      subst k0
      simp only [step, answer, q₁, e, v₁, v₂, q, ne_eq, not_true, if_false, if_true, true_and]
      exact early_sim hG h₀ e P q₁ v₂ q
    refine sim_coins fun v => ?_
    simp only [step, answer, q₁, e, v₁, v₂, q, ne_eq, not_true, if_false, q₇]
    exact later_sim hG h₀ e P q₂ v₂ v₃ v₄ q
  · rcases k with _ | k
    · exact sim_coins fun v => by simp only [step, answer, q₁, e]; exact stop_sim hG h₀ e P q₁
    · exact idle' (fun v => by simp only [step, q₁]) (by simp only [answer, e])

theorem driven (hG : G.Ok) (o : Oracles) (p : Moves G α) : ∀ (m : ℕ) (z : GameState G), Law.Calls startsBatch p 0 → Law.Calls isStart p m →
    Good z → NoBatch z → (∀ τ ∈ z.2.tags, Shut τ.2.1) → At o (fun r => Good r.2 ∧ (∀ τ ∈ r.2.2.tags, Shut τ.2.1) ∧
      r.2.1.runs.length ≤ z.1.runs.length + m ∧ r.2.2.attemptsSpent = z.2.attemptsSpent ∧ leads r.2.1 ≤ leads z.1) (p.serve core z) := by
  induction p with
  | ret a => exact fun m z _ _ u _ v => at_pure ⟨u, v, Nat.le_add_right .., rfl, le_rfl⟩
  | draw q k ih =>
    intro m z c₁ c₂ u nb v r mr
    obtain ⟨b, hb, mr⟩ := (PMF.mem_support_bind_iff ..).1 mr
    exact ih b m z (c₁ b hb) (c₂ b hb) u nb v r mr
  | ask x k ih =>
    intro m z c₁ c₂ u nb v
    have no : startsBatch x = false := by simpa using c₁.1
    have st : ∀ j S key K, x ≠ .start j (.batch S key K) := fun _ _ _ _ e => by subst e; cases no
    refine at_bind (at_self _) fun y d => ?_
    obtain ⟨u', ln, mt, tg⟩ := good_step hG x (.inr nb) u (y := y.1) (z' := y.2) d
    obtain ⟨nb', wv⟩ := nobatch_step hG x u nb (y := y.1) (z' := y.2) d st
    have wv' : y.2 = z ∨ ¬ isWave x := (Classical.em _).imp_left wv
    refine (ih y.1 _ y.2 (by simpa [no] using c₁.2 y.1) (c₂.2 y.1) u' nb' fun τ m => wv'.elim (fun e => v τ (e ▸ m)) fun w =>
      (tg τ m).elim (v τ) fun t => t.resolve_right ?_).mono fun r w => ⟨w.1, w.2.1, by have := c₂.1; have := w.2.2.1; omega,
        w.2.2.2.1.trans (wv'.elim (fun e => by rw [e]) mt), w.2.2.2.2.trans (leads_step hG x u d st)⟩
    rintro ⟨_, _, _, _, rfl, -⟩; exact w rfl
def keyLaw : List (Pair' G) → PMF (List (Pair' G × PairKey))
  | [] => .pure [] | p :: l => (unif PairKey).bind fun k => (keyLaw l).map ((p, k) :: ·)
theorem keys_left (l : List (Pair' G)) (nd : l.Nodup) (op : ∀ p ∈ l, Open p) (I : Ideal G) (new : ∀ p ∈ l, ∀ q ∈ I.shown, q.1 ≠ p) :
    fixed g (Prog.serve ideal (l.mapM fun p => (.ask (.key p) fun k => .ret (p, k) : Caller' G (Pair' G × PairKey))) I) =
      (keyLaw l).map fun r => (r, { I with shown := I.shown ++ r }) := by
  induction l generalizing I with
  | nil => rw [keyLaw, PMF.pure_map, List.append_nil]; rfl
  | cons p l ih =>
    rw [List.mapM_cons, keyLaw, PMF.map_bind]
    show fixed g (ideal (.key p) I >>= _) = _
    rw [ideal, if_pos (op p (.head _)), List.find?_eq_none.2 fun q m => by simpa using new p (.head _) q m]
    refine congrArg _ (funext fun k => ?_)
    show fixed g (Prog.serve ideal (List.mapM _ l >>= _) _) = _
    rw [serve_bind', fixed_bind, ih (List.nodup_cons.1 nd).2 (fun q m => op q (.tail _ m)) _ fun q m x u => (List.mem_append.1 u).elim
      (new q (.tail _ m) x) fun u e => (List.nodup_cons.1 nd).1 (by rw [List.mem_singleton.1 u] at e; exact (show p = q from e) ▸ m), PMF.bind_map, PMF.map_comp]
    exact congrArg _ (funext fun r => congrArg (fun u => PMF.pure (_, ({ I with shown := u } : Ideal G))) (List.append_assoc ..))
theorem keys_right (l : List (Pair' G)) : rights g (l.mapM fun p => (p, ·) <$> sample (unif PairKey)) z = (keyLaw l).map (·, z) := by
  induction l with
  | nil => rw [keyLaw, PMF.pure_map]; rfl
  | cons p l ih =>
    rw [List.mapM_cons, keyLaw, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun k => (rights_then (a := (p, k)) (z' := z) _ rfl).trans ((rights_bind ..).trans ?_))
    rw [ih, PMF.bind_map, PMF.map_comp]; rfl
theorem fixed_ora (p : X α) (I : Ideal G) : fixed g ((p.via fun z => (.ask (.ora z) .ret : Caller' G _)).serve ideal I) =
    (fixed (ora g) p).map (·, I) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, I) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact ih _
theorem rights_via (p : Moves G α) : rights g (p.via move) z = fixed (ora g) (p.serve core z) := by
  induction p generalizing z with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b)
  | ask x k ih => exact (rights_bind ..).trans (by rw [rights_move]; exact (congrArg _ (funext fun r : x.Reply × GameState G => ih r.1)).trans (fixed_bind ..).symm)

def Did (w : Log (plain D)) (i : MoulinMajority.Party G) (r : Request (types G V)) : Prop := ∃ run, w.Started i run (.sign r)
structure Whole' (m : ℕ) (s : Seats D × Ideal G) (t : Books D × GameState G) : Prop where
  (log : s.1.log = t.1.log) (bad : ∀ i, t.1.log.Corrupt i ↔ i ∈ G.corrupt) (mute : ∀ i run y, ¬ t.1.log.Noted i run y)
  (first : s.1.first = t.1.first) (pub : t.1.log.pub.1 = t.1.kept.map (·.2)) (rel : Rel (Did t.1.log) m s.1.recs s.1.mem s.2 t.1 t.2)
theorem honest_iff {w : Log (plain D)} {h c} : (model D).Honest w h c ↔ ¬ w.Corrupt c :=
  ⟨fun u v => u.2 ⟨c, rfl, v, fun x => x.1⟩, fun u => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => u (e ▸ v)⟩⟩
theorem fresh_message (hG : G.Ok) {m s} (J : Whole' m s (B, z)) {f : Forgery (types G V)} (born : B.log.Born f.origin)
    (new : (model D).New B.log B.log.Approved false 4 f) : ∃ x ∈ z.2.stored[(pubs z).findIdx fun x => decide (x.2 ∈ B.log.pub.1 ∧
      f.origin.com.label = x.2.keyNo)]?, holding G V D.level B.log.pub.1 x.2.1 = f.origin ∧
      ∀ y ∈ z.2.sessions, y.1 = x.2.1.keyNo → z.2.Signed y.2.1 → y.2.2.1 ≠ f.msg := by
  obtain ⟨key, mk, hk, one⟩ : Given D.level B.log.pub f.origin := born.resolve_right fun ⟨_, _, _, _, _, _, _, u⟩ => J.mute _ _ _ u
  have lab : f.origin.com.label = key.keyNo := by rw [← hk]; rfl
  obtain ⟨keep, ek⟩ := J.rel.keep
  have : ∃ j, (j, key) ∈ pubs z := by
    rw [J.pub, J.rel.kept, ek] at mk
    simp only [List.mem_map, List.mem_filter] at mk
    obtain ⟨_, ⟨y, u, rfl⟩, rfl⟩ := mk
    exact ⟨y.1, List.mem_map.2 ⟨y, u.1, rfl⟩⟩
  obtain ⟨j, mj⟩ := this
  have lt := List.findIdx_lt_length_of_exists (p := fun x => decide (x.2 ∈ B.log.pub.1 ∧ f.origin.com.label = x.2.keyNo)) ⟨_, mj, decide_eq_true ⟨mk, lab⟩⟩
  have ox := of_decide_eq_true (List.findIdx_getElem (w := lt))
  generalize (pubs z).findIdx _ = no at lt ox ⊢
  have lt' : no < z.2.stored.length := lt.trans_eq (List.length_map _)
  rw [show (pubs z)[no] = (z.2.stored[no].1, z.2.stored[no].2.1) from List.getElem_map _] at ox
  refine ⟨_, List.getElem?_eq_getElem lt', (one _ ox.1 (ox.2.symm.trans lab)).1, fun y my of sg e => ?_⟩
  obtain ⟨S, key', K, ts, past, ed, ne, of', ok⟩ := J.rel.good.duty.waves y my
  have asked (j) (m : j ∈ S) (u : j ∉ G.corrupt) : (j, key') ∈ B.kept ∧ B.log.Approved j ⟨holding G V D.level B.log.pub.1 key', S, f.msg, .attempts ts⟩ := by
    obtain ⟨τ, mτ, e₁, e₂⟩ := sg j (by rw [ed]; exact mem_sdiff.2 ⟨m, u⟩)
    obtain ⟨u, run, s⟩ := J.rel.signed τ mτ S key' K ts _ past (e₂.trans ed) ne
    exact ⟨e₁ ▸ u, j, rfl, run, by rw [show B.log.pub.1 = _ from J.pub]; exact e₁ ▸ e ▸ s⟩
  obtain ⟨j, mj, hj⟩ := exists_honest hG ok
  have mk' : key' ∈ B.log.pub.1 := by rw [J.pub]; exact List.mem_map.2 ⟨_, (asked j mj hj).1, rfl⟩
  obtain ⟨same, big⟩ := one key' mk' ((of'.trans of).trans (ox.2.symm.trans lab))
  have did (c) (m : c ∈ S) (u : ¬ B.log.Corrupt c) := (asked c m fun v => u ((J.bad c).2 v)).2
  refine new _ .first ⟨_, ⟨same, rfl⟩, ?_, fun c m u => did c m (honest_iff.1 u), nofun⟩
  refine big.trans ((Nat.add_le_add_right ok.2.2.1 _).trans ((card_union_of_disjoint (s := S) (disjoint_left.2 fun c m v =>
    (mem_sdiff.1 v).2 (ok.1 m))).symm.trans_le (card_le_card fun c m => mem_filter.2 ((mem_union.1 m).elim (fun m => ⟨?_, ?_⟩) fun m => ?_))))
  · rw [← same]; exact mem_filter.2 ⟨mem_univ _, key', mk', rfl, (mem_filter.1 (ok.1 m)).2.symm⟩
  · by_cases u : B.log.Corrupt c
    exacts [.inr fun v => honest_iff.1 v u, .inl (did c m u)]
  · have := mem_inter.1 (mem_sdiff.1 m).1
    exact ⟨this.1, .inr fun v => honest_iff.1 v ((J.bad c).2 this.2)⟩
theorem last_step (hG : G.Ok) (o : Oracles) (f : Forgery (types G V)) {m s} (J : Whole' m s (B, z)) : fixed o (judged B.log f) true ≤
    fixed o (KeyOnly.stock false false (.forged ((pubs z).findIdx fun x => decide (x.2 ∈ B.log.pub.1 ∧ f.origin.com.label = x.2.keyNo)) f.msg f.sig) z.2) true := by
  obtain ⟨v, hv⟩ : ∃ v, fixed o (verify hash ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ f.msg f.sig) = .pure v := ⟨_, rfl⟩
  have e : fixed o (judged B.log f) = .pure (decide (((v ∧ KeyOnly.weight f.sig.h ≤ 55) ∧
      (model D).Protects B.log true f.origin) ∧ (model D).New B.log B.log.Approved false 4 f)) := by
    show fixed o (.ask (.a _) fun A => (verify hash ⟨_, A, _⟩ f.msg f.sig >>= _) >>= _) = _
    rw [fixed]
    simp only [fixed_bind, hv, PMF.pure_bind, fixed_pure]
    exact congrArg _ (decide_eq_decide.2 Iff.rfl)
  rw [e]
  by_cases u : ((v ∧ KeyOnly.weight f.sig.h ≤ 55) ∧ (model D).Protects B.log true f.origin) ∧ (model D).New B.log B.log.Approved false 4 f
  swap; · simp [u]
  obtain ⟨⟨j, key, sh⟩, hx, ho, fr⟩ := fresh_message hG J u.1.2.1 u.2
  obtain ⟨mu, hm⟩ : ∃ mu, fixed o (digest hash (key.pk (o (.a key.rho))) f.msg) = .pure mu := ⟨_, rfl⟩
  have pk : key.pk (o (.a key.rho)) = ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ := by rw [← ho]; rfl
  refine (PMF.coe_le_one _ _).trans_eq (Eq.symm ?_)
  simp only [KeyOnly.stock, adversaryWins, Option.mem_def.1 hx, Option.elim, fixed_map]
  show ((fixed o (verify hash (key.pk (o (.a key.rho))) f.msg f.sig >>= _)).map _) true = _
  rw [fixed_bind, pk, hv, PMF.pure_bind, ← pk, fixed_bind, hm, PMF.pure_bind]
  refine (congrArg (· true) ((PMF.pure_map ..).trans (congrArg _ ?_))).trans (PMF.pure_apply_self _)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨u.1.1.1, fr⟩, by simpa [KeyOnly.Counts] using u.1.1.2⟩

theorem countable_cells : ∀ z, Countable (Cells G z) := fun z => by
  rcases z with (⟨_, x⟩ | ⟨_, x⟩ | _) | z
  iterate 2 cases x <;> infer_instance
  · infer_instance
  · cases z <;> infer_instance
theorem ideal_le (hG : G.Ok) {n₀ M₀ S₀ M} (room : Room D.driver n₀ M₀ S₀ M) {β} {fin : Log (plain D) → α → X Bool}
    {last : α → Books D → Both G β} {verdict : β → State G → X Bool} (ends : ∀ (g : Fix G) m f s B z, Whole' m s (B, z) → fixed (ora g) (fin B.log f) true ≤
      fixed g ((last f B).serve (Hop.under _ core) z >>= fun r => second (verdict r.1 r.2.2)) true) (A)
    (hM : Common.Sends Threshold.Move.isOracle A M) : (ideal' G).chance ((world D fin).run A) ≤ (game verdict).chance ((relay D last).run A) := by
  have := countable_cells (G := G)
  rw [ideal', world_on, game, comp_on]
  refine on_le_budget _ (!Threshold.Move.isOracle ·) M (fun _ => Whole') (fun g F F' h => ?_) (fun g m x s t F F' J h => ?_) (fun g m f s t J => ?_) A hM
  · show avg (fixed g (_ <$> (opening D).serve ideal ⟨[], [], []⟩)) F ≤ avg (fixed g (_ <$> ((relay D last).first ()).serve (Hop.under _ core) GameState.init)) F'
    refine le_of_le_of_eq ?_ (mean_map ..).symm
    rw [mean_map, opening, serve_bind', mean_bind, fixed_ora, avg_map]
    refine le_of_le_of_eq ?_ (congrArg (avg · _) ((rights_bind ..).trans (congrArg (PMF.bind · _) (rights_via D.driver))).symm)
    rw [avg_bind]
    refine avg_le_avg fun ⟨⟨v, keep⟩, z⟩ mz => ?_
    obtain ⟨gd, sh, ln, mt, ld⟩ := driven hG (ora g) D.driver S₀ .init room.1 (by convert room.2.2.2.1 using 2; rename_i x; cases x <;> rfl) good_init ⟨nofun, nofun⟩ nofun _ mz
    show avg (fixed g (Prog.serve ideal (_ >>= _) _)) _ ≤ avg (rights g (List.mapM _ (corruptPairs G) >>= _) z) _
    rw [serve_bind', mean_bind, keys_left (corruptPairs G) (Finset.nodup_toList _) (fun p m => (mem_opened.1 m).2) _ (fun _ _ _ m => by cases m), avg_map]
    erw [rights_bind, keys_right, PMF.bind_map, avg_bind]
    refine avg_le_avg fun shown _ => (mean_ret ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    have e₁ : (z.2.stored.filter (keep ·.2.1)).map (·.2.1) = ((pubs z).filter (keep ·.2)).map (·.2) := by
      simp [pubs, List.filter_map, comp_def]
    have e₂ (i) (u : i ∈ G.corrupt) : mine (z.2.stored.filter (keep ·.2.1)) i = ((pubs z).filter (keep ·.2)).map fun y => (y.1, y.2, 0) := by
      rw [pubs, List.filter_map, List.map_map]
      exact List.map_congr_left fun y m => if_neg fun e : y.1 = i =>
        gd.pubs (y.1, y.2.1) (List.mem_map.2 ⟨y, (List.mem_filter.1 m).1, rfl⟩) (e ▸ u)
    have J : Whole' (D := D) M (⟨⟨((z.2.stored.filter (keep ·.2.1)).map (·.2.1), v), G.corrupt.toList.map .corrupt⟩, z.2.stored.filter (keep ·.2.1), fun _ _ => {}, fun _ _ => none⟩,
        ⟨shown, [], []⟩) (⟨⟨(((pubs z).filter (keep ·.2)).map (·.2), v), G.corrupt.toList.map .corrupt⟩, (pubs z).filter (keep ·.2), shown, [], [],
        fun _ _ => none, fun _ _ => none⟩, z) := by
      refine ⟨congrArg (fun x => (⟨(x, v), _⟩ : Log (plain D))) e₁, fun i => by simp [Log.Corrupt], fun i run y ⟨x, o, l, m, _⟩ => by simp at m, rfl, rfl,
        rfl, rfl, by simp [pubs, List.filter_map, comp_def], ⟨keep, rfl⟩, gd, ?_, fun _ => rfl, nofun, nofun, nofun, nofun,
        fun _ _ => .inl ⟨rfl, rfl⟩, nofun, fun τ m S key K ts msg past e ne => (ne (sh τ m ⟨S, key, K, by rw [e]⟩ _ (by rw [e]; rfl))).elim, nofun⟩
      obtain ⟨-, -, -, -, r₁, r₂, r₃⟩ := room
      have : leads (GameState.init : GameState G).1 = 0 := rfl
      have : (GameState.init : GameState G).1.runs.length = 0 := rfl
      have : (GameState.init : GameState G).2.attemptsSpent = 0 := rfl
      dsimp only at ln mt ld ⊢; omega
    have := h ((((pubs z).filter (keep ·.2)).map (·.2), v),
      fun i => if i ∈ G.corrupt then some ((((pubs z).filter (keep ·.2)).map fun y => (y.1, y.2, 0), fun j => (shown.lookup (pairOf i j)).getD 0), fun _ => (none, {})) else none) _ _ J
    refine le_of_eq_of_le ?_ (le_of_le_of_eq this ?_)
    swap; · rfl
    refine congrArg F (Prod.ext (Prod.ext (Prod.ext e₁ rfl) (funext fun i => ?_)) rfl)
    dsimp only; split_ifs with u
    · rw [e₂ i u]
    · rfl
  · obtain ⟨⟨w, l, mm, fs⟩, I⟩ := s
    obtain ⟨B, z⟩ := t
    obtain rfl : w = B.log := J.log
    obtain rfl : fs = B.first := J.first
    have same {r} (J : Whole' m (⟨B.log, l, mm, B.first⟩, I) (B, z)) : avg (PMF.pure (r, (⟨B.log, l, mm, B.first⟩ : Seats D), I)) F ≤ avg (PMF.pure (r, B, z)) F' := by
      rw [avg_pure, avg_pure]; exact h _ _ _ J
    have less : Whole' m (⟨B.log, l, mm, B.first⟩, I) (B, z) := { J with rel := J.rel.mono (fun _ _ => id) (by omega) }
    cases x with
    | oracle y =>
      rcases y with y | ⟨k, y⟩
      · exact same less
      show avg (fixed g (_ <$> (ideal (.ask k y) I >>= _))) F ≤ avg (fixed g (_ <$> (front (.oracle (.inr (k, y))) B).serve _ z)) F'
      rw [ideal, front, J.rel.shown]
      cases B.shown.find? fun p => decide (p.2 = k ∧ p.1 = y.pair) <;> exact same less
    | corrupt i => exact same less
    | ideal _ y => exact y.elim
    | step i run y =>
      show avg (fixed g (_ <$> (moving (.step i run y) _).serve ideal I)) F ≤ avg (fixed g (_ <$> (front (.step i run y) B).serve _ z)) F'
      rw [moving, front]
      split_ifs with u
      swap; · exact same less
      have S := step_sim (g := g) (n := run.unpair.1) (did' := fun j r => Did B.log j r ∨ j = i ∧ y = .inl (.sign r)) hG J.rel
        (mt (J.bad i).2 u.1) (slot (B.first i run.unpair.1) run.unpair.2) y (fun _ _ => .inl) fun _ e => .inr ⟨rfl, e⟩
      refine le_of_eq_of_le ?_ (le_of_le_of_eq (S (fun r => F ((stepped ⟨B.log, l, mm, B.first⟩ i run y r.1).1, (stepped ⟨B.log, l, mm, B.first⟩ i run y r.1).2, r.2))
        (fun r => F' (some (D.code r.1.1, []), { r.1.2 with
          log := B.log.add (.step i run y (D.code r.1.1) [])
          first := update B.first i (update (B.first i) run.unpair.1 (some ((B.first i run.unpair.1).getD run.unpair.2))) }, r.2)) fun o m' I' B' z' N => h _ _ _
          ⟨rfl, fun j => (by simp [Log.Corrupt, Log.add] : _ ↔ B.log.Corrupt j).trans (J.bad j), fun j run' y' ⟨x, o', l', v, v'⟩ => ?_,
            rfl, J.pub.trans (by rw [J.rel.kept, N.kept]), ?_⟩) ?_)
      · rw [mean_map, avg_bind]
        refine (mean_draw ..).trans (congrArg _ (funext fun v => ?_))
        rw [serve_map', mean_map]; rfl
      · rcases List.mem_cons.1 v with v | v
        · cases v; cases v'
        · exact J.mute j run' y' ⟨x, o', l', v, v'⟩
      · have N' := N.mono (did' := Did (B.log.add (.step i run y (D.code o) []))) (fun j r v => v.elim
          (fun ⟨run', a, b, v⟩ => ⟨run', a, b, .tail _ v⟩) fun ⟨e₁, e₂⟩ => ⟨run, D.code o, [], by rw [e₁, ← e₂]; exact .head _⟩) le_rfl
        exact ⟨N'.1, N'.2, N'.3, N'.4, N'.5, N'.6, N'.7, N'.8, N'.9, N'.10, N'.11, N'.12, N'.13, N'.14, N'.15⟩
      · symm; refine (mean_map ..).trans ?_; erw [serve_map', mean_map]; rfl
  · obtain ⟨B, z⟩ := t
    rw [fixed_map, closing, fixed_ora, PMF.map_comp, J.log]
    exact le_of_eq_of_le (congrArg (· true) (PMF.map_id _)) (ends g m f s B z J)
end MoulinMajority.Sessions
