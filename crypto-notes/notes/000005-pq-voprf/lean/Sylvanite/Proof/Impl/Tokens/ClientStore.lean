import Sylvanite.Proof.Impl.Tokens.ClientRel
import Sylvanite.Proof.Defs.Tokens.Shared
import Sylvanite.Proof.Math.Tokens.Drawn
import Sylvanite.Proof.Math.Tokens.Budget
import Sylvanite.Proof.Math.Tokens.AuthRound
/-! Client objects over a shared store: single use of tokens and the failure budget, for the code. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client
set_option linter.unusedSectionVars false

theorem flatMap_inj {α} {p : Parser α} {WF enc} (h : Reads p WF enc) (ne : ∀ x, enc x ≠ []) {l l' : List α}
    (a : ∀ x ∈ l, WF x) (b : ∀ x ∈ l', WF x) (e : l.flatMap enc = l'.flatMap enc) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons y _ => simp [ne y] at e
  | cons x l ih => cases l' with
    | nil => simp [ne x] at e
    | cons y l' =>
      obtain ⟨rfl, r⟩ := h.inj (a x (.head _)) (b y (.head _)) e
      rw [ih (fun z hz => a z (.tail _ hz)) (fun z hz => b z (.tail _ hz)) r]

theorem times_rw (l : List ℕ) (h : ∀ t ∈ l, t < 2 ^ 64) : ∀ l' ∈ Rec.readTimes (Rec.encTimes l), l' = l := by
  intro l' e
  rcases (Rec.readTimes_iff ..).1 e with ⟨e, -⟩ | ⟨ok, e⟩
  · exact absurd e (Rec.encTimes_ne_nil _)
  · exact (flatMap_inj (reads_getBe 8) (fun _ => by simp [be_cons]) h ok.2
      (List.append_inj_right e (by simp [be]))).symm

theorem wallet_rw (w : Wallet Bytes Bytes) (hv : w.version < 2 ^ 64) (h : ∀ x ∈ w.held, Rec.HeldOk x.row) :
    ∀ x ∈ decWallet w.bytes, x = w := by
  intro x e
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 e)
  clear e
  rcases (Rec.readWallet_iff ..).1 ey with ⟨e, -⟩ | ⟨ok, e⟩
  · exact absurd e (Rec.encWallet_ne_nil _)
  · have v := Rec.encWallet_version (w := (w.version, _)) hv ok.1 e
    have l := flatMap_inj Rec.reads_getHeld (fun _ => by simp [Rec.encHeld, vecN, be_cons]) (l := w.held.map Cred.row)
      (by simpa using h) ok.2.2 (List.append_inj_right (List.append_inj_right e (by simp [be])) (by simp [be]))
    rw [← v, ← l, List.map_map]
    obtain ⟨a, b⟩ := w
    simp only [Wallet.mk.injEq, true_and]
    exact List.map_id'' (fun _ => rfl) _

theorem dec_held {b w} (h : decWallet b = some w) : ∀ x ∈ w.held, Rec.HeldOk x.row := by
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  exact (Rec.readWallet_ok e).2.2 z hz

theorem credV_wf (x) : (credV x).pair.1.WF := by
  simp only [credV, credOf, Cred.pair, Inp.token, tokenV, Token.WF, bytesV_len]; scalar_tac

def storeV (s : Shared.Store) : Store Bytes := ⟨fun _ _ => [], s.failures, s.wallet⟩

theorem u8_eq (r : U8) (n : U8) : r = n ↔ r.val = n.val := ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

theorem answers_rel {k s a ev s'} {a' : MAct} (h : Shared.Answers k s a ev s') (e : actionV a = a'.bytes)
    (h1 : a' ≠ .read 2) (h2 : ∀ x y, a' ≠ .swap 2 x y)
    (h3 : ∀ old new, a' = .swapW old new → ∀ x ∈ decWallet new.bytes, x = new) :
    Answers decWallet k (storeV s) a' (evOf a' ev) (storeV s') := by
  cases h with
  | fail => cases a' <;> exact .fail ..
  | @read r b kept hb =>
    cases a' <;> simp only [actionV, Action.bytes, reduceCtorEq, BAction.read.injEq] at e
    · subst e
      obtain rfl := kept.resolve_left fun q => h1 (by rw [q]; rfl)
      have : evOf (.read 3) (.Bytes b) = .bytes ((storeV s).get k 3) := congrArg Event.bytes hb
      exact this ▸ .read _ 3
    · obtain rfl : r = 2#u8 := (u8_eq ..).2 e
      simp only [evOf, eventV, BEvent.wallet]
      split
      · rw [show vV b = (storeV s).wallet k from hb]; exact .readW _
      · exact .fail ..
  | @swap r old new ev kept ho hev =>
    have hev' : ∀ a' : MAct, a' ≠ .readW → a'.isRandom = false → evOf a' ev = .flag true ∨ ∃ e, evOf a' ev = .failed e := by
      intro a' x y
      rcases hev with rfl | ⟨e, rfl⟩ <;> cases a' <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
    cases a' <;> simp only [actionV, Action.bytes, reduceCtorEq, BAction.swap.injEq] at e
    · obtain ⟨rfl, rfl, rfl⟩ := e
      obtain rfl := kept.resolve_left fun q => h2 _ _ (by rw [q]; rfl)
      rw [show vV old = (storeV s).get k 3 from ho]
      exact .swap _ 3 _ _ (hev' _ nofun rfl)
    · obtain ⟨e1, rfl, e3⟩ := e
      obtain rfl : r = 2#u8 := (u8_eq ..).2 e1
      rename_i nw
      have := hev' (.swapW (vV old) nw) nofun rfl
      have h3 := h3 _ _ rfl
      rw [show vV old = (storeV s).wallet k from ho] at this ⊢
      exact .swapW _ _ (vV new) _ this (e3 ▸ h3)
  | @miss r old new ho =>
    cases a' <;> simp only [actionV, Action.bytes, reduceCtorEq, BAction.swap.injEq] at e
    · obtain ⟨rfl, rfl, rfl⟩ := e
      by_cases q : r = 3#u8
      · subst q; exact .miss _ 3 _ _ ho
      · exact .other _ _ _ nofun (fun _ _ x => q ((u8_eq ..).2 (by injection x))) nofun nofun
    · obtain ⟨e1, rfl, -⟩ := e
      obtain rfl : r = 2#u8 := (u8_eq ..).2 e1
      exact .missW _ _ _ ho
  | other _ x y =>
    refine .other _ _ _ ?_ ?_ ?_ ?_
    · rintro rfl; cases a <;> simp only [actionV, Action.bytes, reduceCtorEq, BAction.read.injEq] at e
      exact x _ rfl (.inr ((u8_eq ..).2 e))
    · rintro _ _ rfl; cases a <;> simp only [actionV, Action.bytes, reduceCtorEq, BAction.swap.injEq] at e
      exact y _ _ _ rfl (.inr ((u8_eq ..).2 e.1))
    · rintro rfl; cases a <;> simp only [actionV, Action.bytes, reduceCtorEq, BAction.read.injEq] at e
      exact x _ rfl (.inl ((u8_eq ..).2 e))
    · rintro _ _ rfl; cases a <;> simp only [actionV, Action.bytes, reduceCtorEq, BAction.swap.injEq] at e
      exact y _ _ _ rfl (.inl ((u8_eq ..).2 e.1))

theorem random_rel {l l'} (h : List.Forall₂ PairRel l l') : l.any (Runs.isRandom ·.1) = l'.any (·.1.isRandom) := by
  induction h with
  | nil => rfl
  | @cons x y _ _ e _ ih =>
    obtain ⟨a, _⟩ := x; obtain ⟨b, _⟩ := y
    rw [List.any_cons, List.any_cons, ih]; congr 1
    have := e.1
    cases a <;> cases b <;> first | rfl | cases this

theorem failure_rel (c) {a} {a' : MAct} (e : actionV a = a'.bytes) (ev) :
    Runs.Failure c (a, ev) ↔ Failure (cfgV c) (a', evOf a' ev) ∧ (a'.isBlind ∨ a'.isFinalize) := by
  cases a <;> cases a' <;> first | cases e | skip
  case Blind.blind =>
    cases ev <;> simp [Runs.Failure, Failure, evOf, eventV, BEvent.plain, Event.toBytes, Action.isBlind, cfgV, kindV]
    split <;> simp <;> omega
  case Finalize.finalize =>
    cases ev <;> simp [Runs.Failure, Failure, evOf, eventV, BEvent.plain, Action.isFinalize, cfgV, kindV, asV]
  all_goals simp [Runs.Failure, Failure]


abbrev MWorld := Client.World L Bytes Bytes Bytes

structure SRel (c : ℕ → accept.Config) (w : Shared.World) (w' : MWorld) : Prop where
  reach : w'.Reach (fun i => cfgV (c i)) decWallet
  store : w'.store = storeV w.store
  obj : ∀ i, Rel (c i) (w.obj i) (w'.obj i)
  version : ∀ i old new, (w'.obj i).act = .swapW old new → new.version < 2 ^ 64
  shown : w.shown = w'.shown.map Cred.header
  made : ∀ x ∈ w'.made, x.pair.1.WF
  drawn : w'.drawn.Sublist w.drawn
  begun : w.begun = w'.begun
  failed : w.failed c = w'.failed fun i => cfgV (c i)

theorem got_wf {c o} {o' : MObj} (h : Rel c o o') {p got} (e : o'.pos = .addRead p got ∨ o'.pos = .addSwap p got) :
    ∀ x ∈ got, Rec.HeldOk x.row := by
  have i := h.inv
  have q := h.pos
  intro x hx
  rcases e with e | e <;> rw [e] at i q <;> have j := i.2 x hx <;> cases hp : o.pos <;> rw [hp] at q <;> cases q <;>
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx <;> exact ⟨credV_wf y, j, by show y.ends.val < _; scalar_tac⟩

open Classical in
theorem SRel.write {c w w'} (h : SRel c w w') (i old new) (e : (w'.obj i).act = .swapW old new) :
    ∀ x ∈ decWallet new.bytes, x = new := by
  refine wallet_rw new (h.version i old new e) fun x hx => ?_
  have l := (once_inv h.reach).1 i
  have p := List.count_pos_iff.2 hx
  cases q : (w'.obj i).pos <;> rw [q, e] at l <;> first | (cases l; done) | exact absurd rfl (l _ _) | skip
  · obtain ⟨_, v, _, ⟨⟩, d, l⟩ := l
    exact dec_held d x (List.count_pos_iff.1 (by have := l x; omega))
  · obtain ⟨_, v, _, ⟨⟩, d, l⟩ := l
    have := l x
    by_cases m : x ∈ v.held
    · exact dec_held d x m
    · rw [List.count_eq_zero_of_not_mem m] at this
      exact got_wf (h.obj i) (.inr q) x (List.count_pos_iff.1 (lt_of_lt_of_le p (this.trans_eq (zero_add _))))
  · obtain ⟨_, _, ⟨⟩⟩ := l; cases hx

def swap3 : machine.Action → Bool | .Swap r .. => r = 3#u8 | _ => false
def swap3' : MAct → Bool | .swap r .. => r = 3 | _ => false

theorem begun_got (w : Shared.World) (i ev s) {o : Runs.Run} {a x l} (e : o.cur = (a, x) :: l) :
    (w.play i (.got ev) o s).begun = (if swap3 a ∧ ¬ l.any (Runs.isRandom ·.1) then [o.now.val] else []) ++ w.begun := by
  simp only [Shared.World.begun, Shared.World.play, List.filterMap_cons, e]
  cases a <;> simp only [swap3, Bool.false_eq_true, false_and, if_false, List.nil_append, decide_eq_true_eq]
  split_ifs <;> rfl

theorem begun_got' (c) (w : MWorld) (i ev s) : (w.play c i (.got ev) s).begun =
    (if swap3' (w.obj i).act ∧ ¬ (w.obj i).cur.any (·.1.isRandom) then [(w.obj i).now] else []) ++ w.begun := by
  simp only [World.begun, World.play, List.filterMap_cons, Obj.move]
  cases (w.obj i).act <;> simp only [swap3', Bool.false_eq_true, false_and, if_false, List.nil_append, decide_eq_true_eq]
  rename_i r _ _
  by_cases q : r = 3
  · subst q; by_cases z : (w.obj i).cur.any (·.1.isRandom) <;> simp [z]
  · simp [q]

open Classical in
theorem failed_got' (c) (w : Shared.World) (i ev s) {o : Runs.Run} {a x l} (e : o.cur = (a, x) :: l) :
    (w.play i (.got ev) o s).failed c = (if Runs.Failure (c i) (a, x) then [o.now.val] else []) ++ w.failed c := by
  simp only [Shared.World.failed, Shared.World.play, List.filterMap_cons, e]
  split_ifs <;> rfl

theorem swap3_rel {a} {a' : MAct} (e : actionV a = a'.bytes) : swap3 a = swap3' a' := by
  cases a <;> cases a' <;> first | rfl | cases e | skip
  · simp [swap3, swap3', u8_eq]
  · simp only [actionV, Action.bytes, BAction.swap.injEq] at e
    simp [swap3, swap3', u8_eq, e.1]

theorem move_got {c} {o n : Runs.Run} {ev} (e : o.move c (.got ev) = some n) :
    n.cur = (o.act, ev) :: o.cur ∧ n.now = o.now := by
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨rfl, rfl⟩

open Classical in
theorem SRel.play {c w w'} (h : SRel c w w') {i mv o s} (e : (w.obj i).move (c i) mv = some o)
    (hr : (w'.play (fun i => cfgV (c i)) i (moveOf (w'.obj i).act mv) (storeV s)).Reach (fun i => cfgV (c i)) decWallet)
    (hv : ∀ old new, ((w'.obj i).move (cfgV (c i)) (moveOf (w'.obj i).act mv)).act = .swapW old new → new.version < 2 ^ 64) :
    SRel c (w.play i mv o s) (w'.play (fun i => cfgV (c i)) i (moveOf (w'.obj i).act mv) (storeV s)) := by
  obtain ⟨n, e', r⟩ := (h.obj i).move mv
  obtain rfl : n = o := Option.some.inj (e'.symm.trans e)
  have r0 := h.obj i
  refine ⟨hr, rfl, fun j => ?_,
    play_obj (P := fun _ (o : MObj) => ∀ old new, o.act = .swapW old new → new.version < 2 ^ 64) h.version hv,
    ?_, ?_, ?_, ?_, ?_⟩
  · by_cases q : j = i
    · subst q; simpa [Shared.World.play, World.play] using r
    · simpa [Shared.World.play, World.play, q] using h.obj j
  · have := h.shown
    simp only [Shared.World.shown, World.shown, Shared.World.play, World.play, List.filterMap_cons] at this ⊢
    have ea := r.act
    generalize n.act = a at ea ⊢
    generalize (Obj.move (cfgV (c i)) (w'.obj i) (moveOf (w'.obj i).act mv)).act = a' at ea ⊢
    cases a <;> cases a' <;> first | exact this | cases ea | skip
    simp only [actionV, Action.bytes, BAction.header.injEq, vV_eq] at ea
    simp only [List.map_cons, this, ea]
  · intro x hx
    simp only [World.made, World.play, List.flatMap_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · exact (got_wf r (.inl ‹_›) x hx).1
      · cases hx
    · exact h.made x hx
  all_goals
    cases mv with
    | begin => first | exact h.drawn.trans (List.sublist_append_right ..) | exact h.begun | exact h.failed
    | got ev => ?_
  all_goals
    obtain ⟨c1, c2⟩ := move_got e
    have ea := r0.act
  · simp only [Shared.World.drawn, World.drawn, Shared.World.play, World.play, List.flatMap_cons, c1, moveOf]
    refine List.Sublist.append ?_ h.drawn
    generalize (w.obj i).act = a at ea ⊢
    generalize (w'.obj i).act = a' at ea ⊢
    cases a' <;> cases ev <;> simp only [evOf, eventV, BEvent.plain, BEvent.wallet, BEvent.nonces] <;>
      first | exact List.nil_sublist _ | skip
    · split_ifs <;> exact List.nil_sublist _
    · cases a <;> first | cases ea | skip
      split_ifs
      · simp [chunks]
      · exact List.nil_sublist _
  · rw [begun_got _ _ _ _ c1, moveOf, begun_got', random_rel r0.cur, swap3_rel ea, c2, r0.now, h.begun]
  · rw [failed_got' _ _ _ _ _ c1, moveOf, failed_got, c2, r0.now, h.failed]
    simp only [failure_rel _ ea]

open Classical in
theorem shared_rel {c w} (h : Shared.Reach c w) : ∃ w', SRel c w w' := by
  induction h with
  | init f hc hm =>
    refine ⟨⟨_, fun _ => {}, []⟩, .init _ ?_, rfl, fun i => rel_init (hc i) hm, nofun, rfl, nofun, .slnil, rfl, rfl⟩
    rintro k _ ⟨⟩; rfl
  | @begin w i op f og now o _ e ih =>
    obtain ⟨w', r⟩ := ih
    exact ⟨_, r.play e (r.store ▸ r.reach.begin ..) fun _ _ x =>
      ((calm_start (dec := decWallet) ..).2.2.2 _ _ x).elim⟩
  | @got w i ev s o _ _ ha e ih =>
    obtain ⟨w', r⟩ := ih
    have sh := act_shape (r.obj i).reach
    have a := answers_rel ha (r.obj i).act sh.1 sh.2 (r.write i)
    rw [← r.store] at a
    refine ⟨_, r.play e (r.reach.got i _ _ a) fun old new x => ?_⟩
    have k := (step_keeps (cfgV (c i)) (w'.obj i).mem ((once_inv r.reach).1 i) a).2.2
    exact (k old new x).2.2.2.trans_lt (by simp [top])

theorem SRel.budget {c w w'} (r : SRel c w w') {n δ} (hn : ∀ i, (c i).failures.val ≤ n) (hδ : δ ≤ 3600)
    (hb : ∀ t ∈ w.begun, t < 2 ^ 64) (hp : w.begun.Pairwise fun later earlier => earlier ≤ later + δ) :
    BInv (fun i => cfgV (c i)) n δ w' :=
  budget_inv r.reach times_rw (fun _ _ e => (Rec.readTimes_ok e).2) (r.begun ▸ hb) hn hδ (r.begun ▸ hp)

theorem begun_lt (w : Shared.World) : ∀ t ∈ w.begun, t < 2 ^ 64 := by
  intro t ht
  obtain ⟨x, -, e⟩ := List.mem_filterMap.1 ht
  split at e
  · split at e <;> cases e
    scalar_tac
  · cases e

theorem SRel.open {c w w' n δ} (r : SRel c w w') (b : BInv (fun i => cfgV (c i)) n δ w') {i}
    (h : Runs.isBlind (w.obj i).act ∨ Runs.isFinalize (w.obj i).act) : (w'.obj i).pos.isOpen = true := by
  have a := (r.obj i).act
  have t := (b.tied i).2.2.1
  have g : (w'.obj i).act.isBlind ∨ (w'.obj i).act.isFinalize := by
    generalize (w.obj i).act = x at a h
    generalize (w'.obj i).act = y at a
    cases x <;> first | (rcases h with h | h <;> cases h; done) | skip
    all_goals cases y <;> first | exact .inl rfl | exact .inr rfl | cases a
  cases p : (w'.obj i).pos <;> rw [p] at t <;> first | rfl | simp [t.1, t.2] at g

theorem budget : Shared.Budget := fun c w n δ h hn hδ hp I t hI ho => by
  obtain ⟨w', r⟩ := shared_rel h
  have b := r.budget hn hδ (begun_lt w) hp
  have := b.bound I.toFinset t
  have e : ∑ i ∈ I.toFinset, (w'.obj i).due = (I.map fun i => (w.obj i).now.val : List ℕ) := by
    rw [List.sum_toFinset _ hI]
    clear this hI
    induction I with
    | nil => rfl
    | cons i I ih =>
      rw [List.map_cons, List.sum_cons, ih fun j hj => ho j (.tail _ hj), Obj.due, if_pos (r.open b (ho i (.head _))),
        (r.obj i).now]; rfl
  simp only [World.due, e, Multiset.coe_add, Multiset.filter_coe, Multiset.coe_card, ← r.failed] at this
  exact this

theorem header_nonce {x y : Token × Bytes} (hx : x.1.WF) (hy : y.1.WF) (e : headerOf x.1 x.2 = headerOf y.1 y.2) :
    x.1.nonce = y.1.nonce := by
  simp only [headerOf, List.append_assoc, List.append_cancel_left_eq] at e
  rw [Token.enc_inj hx hy (b64_injective (List.append_inj_left e (by rw [length_b64, length_b64, hx.length_enc, hy.length_enc])))]

open Classical in
theorem showOnce : Shared.ShowOnce := fun c w h => by
  obtain ⟨w', r⟩ := shared_rel h
  have key : ∀ K : List ℕ, K.Nodup → ((w'.shown ++ K.flatMap fun k => held decWallet (w.store.wallet k)).map
      (·.inp.nonce)).Subperm w.drawn := fun K hK => by
    have a : (w'.shown ++ K.flatMap fun k => held decWallet (w.store.wallet k)).Subperm w'.made :=
      List.subperm_iff_count.2 fun x => by
        have := showOnce_sum r.reach x K.toFinset
        rw [r.store, List.sum_toFinset _ hK] at this
        rw [List.count_append, List.count_flatMap]; exact this
    have b : (w'.made.map (·.inp.nonce)).Subperm w'.drawn :=
      List.subperm_iff_count.2 fun y => by simpa using made_drawn r.reach y ∅
    obtain ⟨l, p, s⟩ := a
    exact List.Subperm.trans (List.Subperm.trans ⟨_, p.map _, s.map _⟩ b) r.drawn.subperm
  have wf : ∀ y ∈ w'.shown, y.pair.1.WF := fun y hy => by
    have := showOnce_sum r.reach y ∅
    exact r.made y (List.count_pos_iff.1 (by have := List.count_pos_iff.2 hy; omega))
  refine ⟨fun d => ?_, w'.shown.map Cred.pair, by simpa using wf, by rw [r.shown, List.map_map]; rfl, fun l hl hx => ?_⟩
  · obtain ⟨l, p, s⟩ := key [] .nil
    have := p.nodup_iff.1 (d.sublist s)
    rw [List.flatMap_nil, List.append_nil, List.Nodup, List.pairwise_map] at this
    rw [r.shown, List.Nodup, List.pairwise_map]
    exact this.imp_of_mem fun a b n e => n (header_nonce (x := Cred.pair _) (y := Cred.pair _) (wf _ a) (wf _ b) e)
  · have k := key _ hl
    rw [List.map_append, List.flatMap_map, List.map_flatMap] at k
    rw [List.map_map, List.flatMap_congr (g := fun y => (held decWallet (w.store.wallet y.1)).map (·.inp.nonce))]
    · exact k
    · intro y hy
      obtain ⟨b, hb, e⟩ := hx y hy
      have := c_read_wallet b
      rw [e, WP.spec_ok, hb] at this
      rw [held_eq this.symm, walletV, List.map_map]; rfl

end Sylvanite.Impl.Tok.Cl
