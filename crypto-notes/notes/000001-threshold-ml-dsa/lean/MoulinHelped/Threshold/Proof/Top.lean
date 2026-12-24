import MoulinHelped.Proof.KeyOnly.Top
import MoulinHelped.Threshold.Proof.Keep
open Common Common.Hop Common.Threshold Shared.Gauss Moulin.Proof.OneKey MoulinHelped.Lineage
noncomputable section
namespace MoulinHelped.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch
open MoulinHelped.Approvals (early late pubs)
open Common (Game Layer Nothing Gains onBelow)
open Common.Hop (tools)
open Common.Hop (second on_le on_via comp_on chance_on fixed_bind fixed_map avg_le_avg)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
set_option exponentiation.threshold 6000
variable {G : Setup} {α β σ Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

theorem via_serve' (r : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → σ → Prog Q'' R'' (R' x × σ)) (p : Prog Q R α) (s : σ) :
    (p.via r).serve h s = p.serve (fun x s => (r x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (Law.serve_bind ..).trans (congrArg _ (funext fun y => ih y.1 y.2))
theorem serve_call (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : σ) : (call x).serve h s = h x s := bind_pure (h x s)
theorem serve_map' (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := Law.serve_bind ..
theorem law_lazy (ν : (x : Q) → PMF (R x)) (f : α → β) (p : Prog Q R α) (T : (x : Q) → Option (R x)) :
    ((lawWith (σ := (x : Q) → Option (R x)) (Env.random ν).answer p T).map Prod.fst).map f = lazy ν (f <$> p) T := by
  induction p generalizing T with
  | ret a => exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)
  | draw q k ih =>
    show ((q.bind _).map _).map _ = q.bind _
    rw [PMF.map_bind, PMF.map_bind]; exact congrArg _ (funext fun b => ih b T)
  | ask x k ih =>
    show ((((Env.random ν).answer x T).bind fun r => lawWith (σ := (x : Q) → Option (R x)) (Env.random ν).answer (k r.1) r.2).map _).map _ =
      lazy ν (.ask x fun r => f <$> k r) T
    rw [PMF.map_bind, PMF.map_bind]
    rcases e : T x with _ | v
    · rw [show (Env.random ν).answer x T = (ν x).map fun v => (v, update T x (some v)) by simp only [Env.random, e]]
      simp only [lazy, e]
      exact (PMF.bind_map ..).trans (congrArg _ (funext fun v => ih v _))
    · rw [show (Env.random ν).answer x T = .pure (v, T) by simp only [Env.random, e], PMF.pure_bind]
      simp only [lazy, e]; exact ih v T
theorem map_decide (q : PMF Prop) : q.map (fun b => decide b) true = q True := by
  rw [PMF.map_apply, tsum_eq_single True fun b n => by rw [if_neg fun e => n (eq_true (of_decide_eq_true e.symm))]]; simp
theorem pr_lazy (ν : (x : Q) → PMF (R x)) (p : Prog Q R Prop) :
    (Env.random ν).Pr p = (lazy ν ((fun b => decide b) <$> p) (fun _ => none) true).toReal := by
  rw [← law_lazy ν _ p fun _ => none, map_decide]; exact congrArg (fun q : PMF Prop => (q True).toReal) (PMF.pure_bind ..)

def input (G : Setup) : Unit × (Party G → Option (Machine G)) := ((), fun i => if i ∈ G.corrupt then some [] else none)
def start (G : Setup) : Config (scheme G) := ⟨⟨(), G.corrupt.toList.map .corrupt⟩, fun _ => [], .init⟩
def winOf (w : Log (scheme G)) (l : List (Party G × KeyInfo)) (f : Threshold.Forgery (types G)) : Win :=
  .forged (l.findIdx fun x => decide (Origin w f.origin x)) f.msg f.sig
def common (G : Setup) (last : Threshold.Forgery (types G) → Config (scheme G) → Box.X Bool) :=
  Game.on Box.Ora.law (pure (input G, start G)) (model G).answer last
theorem forgery_eq (level) (A) :
    forgery G level A = (common G fun f c => (fun b => decide b) <$> (model G).unapproved level f c).chance A := by
  rw [forgery, Model.adv, pr_lazy, common, chance_on]
  refine congrArg (fun p => (lazy Box.Ora.law p (fun _ => none) true).toReal) (Eq.trans ?_
    (_root_.map_bind _ ((A (input G)).serve (model G).answer (start G)) fun r => (model G).unapproved level r.1 r.2))
  show _ <$> ((A ((), _)).serve _ _ >>= _) = _ <$> ((A ((), _)).serve _ _ >>= _)
  congr! 6
  split_ifs <;> rfl
def joined (r : (β × Log (scheme G) × (Party G → Machine G)) × GameState G) : β × Config (scheme G) := (r.1.1, ⟨r.1.2.1, r.1.2.2, r.2⟩)
theorem answer_eq (o : Oracles) (x) (c : Config (scheme G)) :
    fixed o ((model G).answer x c) = (fixed o ((front x (c.log, c.state)).serve core c.shared)).map joined := by
  rw [← fixed_map]
  cases x with
  | oracle z => rfl
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; rfl
  | ideal who x =>
    rw [Model.answer, front]
    split_ifs with u
    swap; · rfl
    have : who.filter (fun i => decide (¬ c.log.Corrupt i)) = none := by
      rcases who with _ | i
      exacts [rfl, by simp [Option.filter, u i rfl]]
    rw [serve_map', Functor.map_map]
    show fixed o (_ <$> (x.serve (who.filter _)).serve core c.shared) = _
    rw [this]
    cases x <;> rfl
  | step i n x =>
    rw [Model.answer, front]
    by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)
    swap; · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]; rfl
    rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩, serve_map', Functor.map_map, via_serve']
    show (PMF.pure ()).bind (fun _ => fixed o ((((step i (c.state i) n x).via _).serve _ c.shared) >>= _)) = _
    rw [PMF.pure_bind, via_serve']
    have : (fun (a : Ask G) z => (call (R := Two Box.Ora.Ans Ask.Ans) (.inr a)).serve ((scheme G).link c.log.Corrupt i) z) =
        fun a z => (a.serve (some i)).serve core z := by
      funext a z; rw [serve_call]
      show (a.serve (Option.filter _ (some i))).serve core z = _
      rw [show Option.filter (fun j => decide (¬ c.log.Corrupt j)) (some i) = some i by simp [Option.filter, u.1]]
    rw [this]
    exact congrArg (fun k => fixed o (_ >>= k)) (funext fun ⟨⟨_, _⟩, _⟩ => by
      show Prog.ret _ = Prog.ret _
      simp only [joined]; congr!)
theorem answer_keeps (hG : G.Ok) (o : Oracles) (x) (c : Config (scheme G)) (J : Inv c.log c.state c.shared) :
    At o (fun r => Inv r.2.log r.2.state r.2.shared) ((model G).answer x c) := by
  intro r m
  rw [answer_eq, ← fixed_map] at m
  refine at_map (U := fun r : x.Reply × Config (scheme G) => Inv r.2.log r.2.state r.2.shared) ?_ r m
  cases x with
  | oracle z => exact at_pure (g := o) (a := ((o z, c.log, c.state), c.shared)) J
  | corrupt i => exact at_pure J
  | ideal who x =>
    rw [front]; split_ifs
    · cases x <;> exact at_pure J
    · exact at_pure J
  | step i n x =>
    rw [front]; split_ifs with u
    swap; · exact at_pure J
    rw [serve_map', via_serve']
    exact at_map ((at_step o i n (c.state i) c.shared x).mono fun r T => J.trans hG u.2 T)

theorem fresh_message (hG : G.Ok) {w st z} (J : Inv (G := G) w st z) {f : Threshold.Forgery (types G)} (born : w.Born f.origin)
    (new : (model G).New w w.Approved false 4 f) : ∃ x ∈ z.2.stored[(pubs z).findIdx fun x => decide (Origin w f.origin x)]?,
      holding G x.2.1 = f.origin ∧ ∀ y ∈ z.2.sessions, y.1 = x.2.1.keyNo → z.2.Signed y.2.1 → y.2.2.1 ≠ f.msg := by
  have made {x} (u : Origin w f.origin x) : Made z x.2 := by
    obtain ⟨-, n, aux, s, v⟩ := u
    obtain ⟨-, t, s', m⟩ := J.wrote _ _ _ v
    have e := J.once _ _ _ _ s s'
    cases t with
    | keygen ρ => exact (m _ rfl).1
    | _ => cases e
  obtain ⟨c, -, i, -, n, aux, s, nt⟩ := born.resolve_left id
  obtain ⟨key, wr, ek⟩ := J.noted _ _ _ nt
  obtain ⟨mem, t, s', m⟩ := J.wrote _ _ _ wr
  have origin : Origin w f.origin (i, key) := by
    refine ⟨?_, n, aux, s, wr⟩
    have e := J.once _ _ _ _ s s'
    cases t with
    | keygen ρ =>
      have home := (m ρ rfl).2
      obtain ⟨⟨k, com⟩, msg, sig⟩ := f
      cases e; cases ek; rw [← home]; rfl
    | batch => cases e
    | reshare => cases e
  have lt := List.findIdx_lt_length_of_exists (p := fun x => decide (Origin w f.origin x)) ⟨_, mem, decide_eq_true origin⟩
  have ox := of_decide_eq_true (List.findIdx_getElem (w := lt))
  generalize (pubs z).findIdx _ = no at lt ox ⊢
  have lt' : no < z.2.stored.length := lt.trans_eq (List.length_map _)
  rw [show (pubs z)[no] = (z.2.stored[no].1, z.2.stored[no].2.1) from List.getElem_map _] at ox
  refine ⟨_, List.getElem?_eq_getElem lt', ox.1, fun y my of sg e => ?_⟩
  obtain ⟨S, key', K, ts, past, b, ed, ne, of', ok⟩ := J.core.duty.waves y my
  let W := (Task.batch S key' K : Task G).signers
  have sub : W ⊆ G.members key'.committee := (filter_subset _ _).trans ok.1
  have big : G.threshold key'.committee ≤ #W := (ok.keepers_card hG).ge
  have asked (j) (m : j ∈ W) (u : j ∉ G.corrupt) : (j, key') ∈ pubs z ∧ ∃ sid ∈ y.2.1.sid,
      w.Approved j ⟨holding G key', W, f.msg, .attempts sid ts b⟩ := by
    have s := sg j (by rw [ed]; exact mem_sdiff.2 ⟨m, u⟩)
    have held : (j, key') ∈ pubs z := s.elim (fun ⟨τ, mτ, e₁, e₂⟩ => e₁ ▸ J.core.duty.held τ mτ S key' K (by rw [e₂, ed])) fun v => by
      obtain ⟨x, mx, e⟩ := List.mem_map.1 v
      have := J.core.duty.marked x mx S key' K (by rw [e, ed])
      rwa [e] at this
    have fm : (j, y.2.1) ∈ formed z := s.elim (fun ⟨τ, mτ, e₁, e₂⟩ => List.mem_append_left _ (List.mem_map.2 ⟨τ, mτ, Prod.ext e₁ e₂⟩))
      (List.mem_append_right _)
    obtain ⟨sid, a, n, s⟩ := J.signed _ fm S key' K _ past ed ne (by rw [ed]; exact m)
    exact ⟨held, sid, a, j, rfl, n, by rw [ed] at s; exact e ▸ s⟩
  obtain ⟨j, mj, hj⟩ := exists_honest hG sub (ok.2.1.mono ok.1) big
  obtain ⟨held, sid, hs, -⟩ := asked j mj hj
  obtain ⟨k, mk, ofk, line, -⟩ := J.line _ held
  obtain rfl := made_same hG J.core.sane mk (made ox) (ofk.trans (of'.trans of))
  have did (c) (m : c ∈ W) (u : ¬ w.Corrupt c) : w.Approved c ⟨holding G key', W, f.msg, .attempts sid ts b⟩ := by
    obtain ⟨-, sid', hs', a⟩ := asked c m fun v => u ((J.bad c).2 v)
    cases (Option.mem_def.1 hs).symm.trans hs'; exact a
  exact new _ (ox.1 ▸ line) ⟨_, ⟨rfl, rfl⟩, enough_of sub big did, fun c m u => did c m (honest_iff.1 u), nofun⟩
theorem last_step (hG : G.Ok) (o : Oracles) (f : Threshold.Forgery (types G)) (c : Config (scheme G)) (J : Inv c.log c.state c.shared) :
    fixed o ((fun b => decide b) <$> (model G).unapproved 4 f c) true ≤
      fixed o (KeyOnly.stock false false (winOf c.log (pubs c.shared) f) c.shared.2) true := by
  obtain ⟨v, hv⟩ : ∃ v, fixed o (verify hash ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ f.msg f.sig) = .pure v := ⟨_, rfl⟩
  have e : fixed o ((fun b => decide b) <$> (model G).unapproved 4 f c) = .pure (decide (((v ∧ KeyOnly.weight f.sig.h ≤ 55) ∧
      (model G).Protects c.log true f.origin) ∧ (model G).New c.log c.log.Approved false 4 f)) := by
    show fixed o (.ask (.a _) fun A => _ <$> (((verify hash ⟨_, A, _⟩ f.msg f.sig >>= _) >>= _) >>= _)) = _
    rw [fixed]
    simp only [fixed_map, fixed_bind, hv, PMF.pure_bind, fixed_pure]
    exact (PMF.pure_map ..).trans (congrArg _ (decide_eq_decide.2 (by rw [show strictAt 4 = true by decide])))
  rw [e]
  by_cases u : ((v ∧ KeyOnly.weight f.sig.h ≤ 55) ∧ (model G).Protects c.log true f.origin) ∧ (model G).New c.log c.log.Approved false 4 f
  swap; · simp [u]
  obtain ⟨⟨j, key, sh⟩, hx, ho, fr⟩ := fresh_message hG J u.1.2.1 u.2
  obtain ⟨mu, hm⟩ : ∃ mu, fixed o (digest hash (key.pk (o (.a key.rho))) f.msg) = .pure mu := ⟨_, rfl⟩
  have pk : key.pk (o (.a key.rho)) = ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ := by rw [← ho]; rfl
  have e' : fixed o (KeyOnly.stock false false (winOf c.log (pubs c.shared) f) c.shared.2) = .pure true := by
    simp only [KeyOnly.stock, winOf, adversaryWins, Option.mem_def.1 hx, Option.elim, fixed_map]
    show (fixed o (.ask (.a key.rho) fun A => verify hash (key.pk A) f.msg f.sig >>= _)).map _ = _
    rw [fixed, fixed_bind, pk, hv, PMF.pure_bind, ← pk, fixed_bind, hm, PMF.pure_bind]
    refine (PMF.pure_map ..).trans (congrArg _ ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨u.1.1.1, fr⟩, decide_eq_true u.1.1.2⟩
  rw [e']; exact (PMF.coe_le_one _ _).trans_eq (PMF.pure_apply_self _).symm

theorem fixed_down (g : (z : Empty ⊕ Box.Ora) → Two Nothing Box.Ora.Ans z) (p : Moves G α) (z : GameState G) :
    fixed g ((down p).serve (Hop.under Nothing core) z) = fixed (fun y => g (.inr y)) (p.serve core z) := by
  induction p generalizing z with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b z)
  | ask x k ih =>
    show fixed g (second (core x z) >>= fun r => (down (k r.1)).serve _ r.2) = fixed _ (core x z >>= fun r => (k r.1).serve core r.2)
    rw [fixed_bind, fixed_bind, fixed_second']
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem toGame_holds : ToGame := fun G A hG => by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have : ∀ z : (toGame G).Z ⊕ Box.Ora, Countable (Two (toGame G).V Box.Ora.Ans z) := fun z => by rcases z with z | z; exacts [z.elim, this z]
  rw [forgery_eq]
  refine (Four.last_le _ (l' := fun f c => KeyOnly.stock false false (winOf c.log (pubs c.shared) f) c.shared.2)
    (l'' := fun _ _ => pure false) (fun _ (c : Config (scheme G)) => Inv c.log c.state c.shared) (fun g => at_pure inv_first) (fun g x c J => answer_keeps hG g x c J)
    (fun g f c J => (last_step hG g f c J).trans le_self_add) A).trans ?_
  rw [Four.chance_false, add_zero, game, comp_on,
    ← on_via (ν' := laws (toGame G).ν Box.Ora.law) (fun z => call (Sum.inr z)) (lazy_second tools _ _)]
  refine on_le _ (fun _ c t => t = ((c.log, c.state), c.shared)) (fun g F F' h => ?_) (fun g x c t F F' e h => ?_) (fun g f c t e => ?_) A
  · exact (avg_pure ..).trans_le ((h _ _ _ rfl).trans_eq (avg_pure ..).symm)
  · subst e
    show avg (fixed g (second _)) F ≤ avg (fixed g (_ <$> (down (front x _)).serve _ _)) F'
    rw [fixed_second', answer_eq, avg_map]
    refine le_of_le_of_eq ?_ (congrArg (avg · F') ((fixed_map ..).trans (congrArg _ (fixed_down g _ _))).symm)
    exact le_of_le_of_eq (avg_le_avg fun r _ => h _ _ _ rfl) (avg_map ..).symm
  · subst e; exact le_rfl

theorem calls_down {c : Move G → Bool} {p : Moves G α} {n} (h : Law.Calls c p n) :
    Law.Spends (onBelow c) (down p) n fun _ _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
def Few (p : Moves G α) : Prop := Law.Calls Move.isOra p 0 ∧ Law.Calls (!Move.isOra ·) p 5
theorem few_step (i : Party G) (m n x) : Few ((step i m n x).via (Ask.serve (some i))) := by
  have idle' : Few ((idle m).via (Ask.serve (some i))) := ⟨trivial, trivial⟩
  have begin' (c t) : Few ((if c = commandOf t then begin m n t else idle m).via (Ask.serve (some i))) := by
    split_ifs
    exacts [⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩⟩, idle']
  have wave' (c d ts msg) : Few ((wave m n c d ts msg).via (Ask.serve (some i))) :=
    ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩⟩
  rcases x with (⟨c, t | _ | _⟩ | ⟨h, c, t | _ | _⟩ | ⟨h, S, msg, _ | ⟨sid, ts, b⟩ | _⟩ | _ | t | _ | ⟨sid, ts, msg⟩) | ⟨r, p⟩ | _ | x | ⟨r, x⟩
  all_goals try first | exact idle' | exact begin' _ _
  · show Few ((if i ∈ S then sign m n _ sid ts b else idle m).via _)
    split_ifs
    swap; · exact idle'
    unfold sign; split
    swap; · exact idle'
    cases b
    exacts [wave' .., ⟨trivial, trivial⟩]
  · show Few ((assist i m n sid ts msg).via _)
    unfold assist; split
    exacts [wave' .., idle']
  · show Few ((if r.request.1 = [] then hear m n r p else idle m).via _)
    split_ifs
    swap; · exact idle'
    unfold hear; split
    iterate 2 exact ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩,
      ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
    exact idle'
  · show Few ((match m.lookup n with
      | some (.early c _) => do let y ← call (Ask.act (.stop c)); pure (((y, none), []), (n, .over) :: m)
      | _ => idle m : Code G).via _)
    split
    exacts [⟨⟨le_rfl, fun _ => trivial⟩, ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩, idle']
  · show Few ((padded m n x).via _)
    unfold padded; split
    exacts [⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩⟩, idle']
  · show Few ((if r.request.1 = [] then onward m n r x else idle m).via _)
    split_ifs
    swap; · exact idle'
    unfold onward; split
    exacts [⟨⟨le_rfl, fun _ => trivial⟩, ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩, idle']
theorem few_front (x : Threshold.Move (scheme G)) (s) (u : ¬ x.isOracle) : Few (front x s) := by
  cases x with
  | oracle z => exact (u rfl).elim
  | corrupt i => exact ⟨trivial, trivial⟩
  | ideal who x =>
    rw [front]; split_ifs
    · cases x
      exacts [⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩, ⟨trivial, trivial⟩]
    · exact ⟨trivial, trivial⟩
  | step i n x =>
    rw [front]; split_ifs
    exacts [⟨Law.calls_map.2 (few_step ..).1, Law.calls_map.2 (few_step ..).2⟩, ⟨trivial, trivial⟩]
theorem passes {A} {v : Gains} {M : ℕ} (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (v.under id 0).Bounds Move.isOra ((toGame G).run A) ∧ Common.Sends Move.isOra ((toGame G).run A) (5 * (M + 2)) := by
  have p := tools.passes _ _ _ _ _ _ _ _ (toGame G) Threshold.Move.isOracle Move.isOra id fun x s u => by
    cases x with
    | oracle z => exact ⟨.ask (Sum.inl (Move.online (.ora z))) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases u
  have own (c w) := (tools.owns _ _ _ _ _ _ _ _ (toGame G) Threshold.Move.isOracle c A M hM).1 (fun _ => True) w
  exact ⟨p.1 ⟨(start G).log, fun _ => []⟩ A v _ (by
      simpa using own (onBelow Move.isOra) 0 ⟨fun _ => trivial, fun x s u _ => calls_down (few_front x s u).1,
        fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩) hv,
    p.2.1 A _ (own _ 5 ⟨fun _ => trivial, fun x s u _ => calls_down (few_front x s u).2, fun _ _ _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩)⟩

theorem againstQuantum : AgainstQuantum := fun G M n d h A ok hs hn hA hM => by
  obtain ⟨hv, hS⟩ := passes ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h hA) hM
  refine (toGame_holds G _ ok).trans (KeyOnly.wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv hS
    (fun j hj => ?_) (fun j hj => ⟨?_, ?_, le_rfl⟩) false).2
  · simp only [Gains.quantum, Gains.under, id, mul_zero, add_zero]
    have : (j : ℝ) ≤ (4096 * (5 * (M + 2) + 2) : ℕ) := by exact_mod_cast hj
    refine max_le (sq_nonneg _) ?_
    gcongr
  · simp only [Gains.quantum, Gains.under]; unfold Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + (j + 1 * h)) (by omega) hs.2.2.1
    simp only [Gains.quantum, Gains.under, id, mul_zero, add_zero]; exact_mod_cast this
theorem againstClassical : AgainstClassical := fun G M n A ok hs hn hA hM => by
  intro N
  obtain ⟨hv, hS⟩ := passes ((tools.meets _ _ _ _ Threshold.Move.isOracle).1 A n hA) hM
  have N0 : 0 ≤ N := by positivity
  refine (toGame_holds G _ ok).trans ((KeyOnly.wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv hS
    (e := (n + 4096 * N) / 2 ^ 512) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, Real.sqrt_nonneg _⟩) false).2.trans (add_le_add le_rfl ?_))
  · simp only [Gains.counted, Gains.under, id, mul_zero, add_zero]
    have : (j : ℝ) ≤ 4096 * N := by simp only [N]; exact_mod_cast hj
    refine max_le (div_nonneg (by positivity) (pow_nonneg zero_le_two _)) ?_
    rw [Nat.cast_one, one_mul, mul_one_div]
    gcongr
  · simp only [Gains.counted, Gains.under]; unfold Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + j) (by omega) hs.2.2.1
    simp only [Gains.counted, Gains.under, id, mul_zero, add_zero]; exact_mod_cast this
  · simp only [Gains.counted, Gains.under, id, mul_zero, add_zero]
    rw [show ((1024 * (5 * (M + 2) + 2) : ℕ) : ℝ) = 1024 * N by simp only [N]; push_cast; rfl, Nat.cast_one, one_mul,
      show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num]
    have : (0 : ℝ) ≤ n + 1024 * N := by positivity
    generalize (n + 1024 * N : ℝ) = y at *
    rw [le_div_iff₀ (by positivity)]
    have p : (0 : ℝ) < 2 ^ 512 := by positivity
    generalize (2 : ℝ) ^ 512 = P at *
    field_simp
    nlinarith
end MoulinHelped.Threshold
