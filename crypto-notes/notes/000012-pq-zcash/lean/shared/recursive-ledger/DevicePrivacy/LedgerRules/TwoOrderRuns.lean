import DevicePrivacy.LedgerRules.TwoOrderBlocks
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Runs under the two orders; what an event tells of its move; requests, disks and inputs fix the run. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders
open List
variable {W : Type} [DecidableEq W]
section
variable {c : Core W} (E : Env W) (w : World c)
def pkey (c : Core W) : Payee W → W | .acct a => pkOf c E a | .word x => x
def Tells : Move c → Ev → Prop
  | .plan p _ tip q tape, e => ∃ hk, e = .plan w.plans.length p tip q.ins (q.outs.map fun x => (acctOf c E (pkey E c x.1), x.2)) q.pub q.cap
      (acctOf c E (pkey E c q.chg)) q.memo q.len q.ext hk tape false
  | .part r to, e => e = .part r to
  | .join r hon hos od, e => e = .join r hon hos.length (if od.isEmpty then range (acts w (r :: hon)) else od) false
  | .press r to, e => e = .press r to false
  | .pressX p _, e => e = .pressX p
  | .prove r _ tip fee dp help, e => ∃ n an ep, w.nodes[tip]? = some n ∧ n.path[dp]? = some an ∧ e = .prove w.packs.length r fee tip an ep help false
  | .job r tip fee dp to, e => ∃ n an, w.nodes[tip]? = some n ∧ n.path[dp]? = some an ∧ e = .job r tip fee an to
  | .send v to, e => e = .send v to
  | .agg a tip op args, e => e = .agg w.packs.length a tip op args false
  | .ask a i _ tip pol to, e => e = .ask w.asks.length a tip i pol to false
  | .serve s _ tip, e => e = .absorb s tip w.packs.length true
  | .answer _ _ tip .., e => ∃ s, e = .absorb s tip 0 false
  | .mine tip vs, e => e = .block 0 tip 0 vs [] true false
  | .forge .., e => e = .block 0 0 0 [] [] false false
  | .offer .., e => e = .offer w.packs.length []
  | .deliver a _ tip, e => e = .deliver a ⟨0, none, 0, 0, none, none, none⟩ tip
  | .credit a i _ tip, e => e = .credit a i tip false
  | .reveal x, e => e = .reveal x
  | .nop, e => e = .nop
def Said (m : Move c) (v : World c) : Prop := ∃ e d, v.ev = e :: w.ev ∧ (v.view = d :: w.view ∧ d.words ⊆ v.K) ∧ Tells E w m e.req
def gco (co : Nat → W) (y : Nat × Nat) (i : Nat) : Nat × W := (y.1, if y.2 = 0 then co (2 * i + 1) else E.nseed (y.2 - 1))
variable {E w}
theorem fold_mem {x : W} : ∀ (xs k : List W), x ∈ xs ∨ x ∈ k → x ∈ xs.foldl (fun l x => if l.contains x then l else x :: l) k
  | [], _, h => h.resolve_left nofun
  | y :: r, k, h => fold_mem r _ (by
    rcases h with h | h
    · rcases mem_cons.1 h with rfl | h
      · right; dsimp only; split; exact contains_iff_mem.1 ‹_›; exact .head _
      · exact .inl h
    · right; dsimp only; split; exact h; exact .tail _ h)
theorem said {m} {u : World c} {e d} (t : Tells E w m e.req) (a : u.ev = w.ev := by rfl) (b : u.view = w.view := by rfl) : Said E w m (u.emit e d) :=
  ⟨e, d, congrArg _ a, ⟨congrArg _ b, fun _ m => fold_mem _ _ (.inl m)⟩, t⟩
theorem fold_name {α} (f : α → List c.Note) (g : α → Option Nat) (k : α → Option NRef) (xs : List α) (u : World c) : ∃ s, xs.foldl (fun w x => w.name (f x) (g x) (k x)) u = { u with names := s } :=
  fold_inv (P := fun v => ∃ s, v = { u with names := s }) _ _ (fun u x _ ⟨s, a⟩ => by subst a; exact ⟨_, rfl⟩) ⟨_, rfl⟩
theorem fold_ev {α} (f : α → List c.Note) (g : α → Option Nat) (k : α → Option NRef) (xs : List α) (u : World c) :
    (xs.foldl (fun w x => w.name (f x) (g x) (k x)) u).ev = u.ev ∧ (xs.foldl (fun w x => w.name (f x) (g x) (k x)) u).view = u.view := by
  obtain ⟨s, e⟩ := fold_name f g k xs u; rw [e]; exact ⟨rfl, rfl⟩
theorem payee_key {y k} (e : payee E w y = some k) : k = pkey E c y ∧ ∀ a, y = .acct a → a ∈ E.accts := by
  cases y <;> obtain ⟨a, b⟩ := ite_some e <;> cases b
  · exact ⟨rfl, fun _ q => by cases q; exact contains_iff_mem.1 a⟩
  · exact ⟨rfl, nofun⟩
theorem outs_key {β γ} {g : β → Nat → γ} : ∀ {l : List (Payee W × β)} {k outs},
    (l.zipIdx k).mapM (fun y => (payee E w y.1.1).map fun z => (z, g y.1.2 y.2)) = some outs →
    outs = ((l.map fun x => (pkey E c x.1, x.2)).zipIdx k).map (fun y => (y.1.1, g y.1.2 y.2)) ∧ (∀ x ∈ l, ∀ a, x.1 = .acct a → a ∈ E.accts) ∧
    ((outs.zip l).map fun x => (acctOf c E x.1.1, x.2.2)) = l.map fun x => (acctOf c E (pkey E c x.1), x.2)
  | [], _, _, e => by cases e; exact ⟨rfl, nofun, rfl⟩
  | x :: l, k, _, e => by
    obtain ⟨_, _, a, b, rfl⟩ := mapM_cons_some e
    obtain ⟨z, a1, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨rfl, a2⟩ := payee_key a1; obtain ⟨p, q, r⟩ := outs_key b
    exact ⟨congrArg _ p, forall_mem_cons.2 ⟨a2, q⟩, congrArg _ r⟩
theorem said_block {m tip b tab held packs hon} (t : Tells E w m (.block 0 (if hon then tip else 0) 0 packs [] hon false)) :
    Said E w m (addBlock E w tip b tab held packs hon) := by
  rw [addBlock_eq]; cases btry E w tip b tab held packs hon <;> exact said t
macro "nx" h:ident : tactic => `(tactic| (replace $h := bind_some $h; obtain ⟨_, _, $h:ident⟩ := $h))
theorem step_said {m v} (h : step E w m = some v) : Said E w m v := by
  cases m with
  | plan p d tip q tape =>
    nx h; nx h
    replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
    replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
    dsimp only at h; rw [(outs_key (g := gco E _) ho).2.2, (payee_key hc).1] at h
    split at h
    · cases h; exact said ⟨_, rfl⟩
    · split at h
      · cases h; exact said ⟨_, rfl⟩
      · cases h; exact said ⟨_, rfl⟩ (fold_ev ..).1 (fold_ev ..).2
  | part => cases (ite_none h).2; exact said rfl
  | join => nx h; cases h; exact said rfl (fold_ev ..).1 (fold_ev ..).2
  | press => cases (ite_none h).2; split; exact said rfl; dsimp only; split <;> exact said rfl
  | pressX => nx h; split at h <;> cases h <;> exact said rfl
  | prove =>
    nx h; nx h; nx h; nx h; cases h
    generalize e : (Option.filter _ (w.plan? _) >>= _ : Option (World c × PackRec c)) = y
    rcases y with _ | y; exact said ⟨_, _, _, ‹_›, ‹_›, rfl⟩
    nx e; nx e; nx e; nx e; nx e; cases e; exact said ⟨_, _, _, ‹_›, ‹_›, rfl⟩
  | job _ _ _ _ to => nx h; nx h; cases h; cases sees E to <;> exact said ⟨_, _, ‹_›, ‹_›, rfl⟩
  | send _ to => cases ite_none' h; split; exact said rfl; cases sees E to <;> exact said rfl
  | agg => nx h; nx h; cases h; exact said rfl
  | ask => nx h; nx h; cases h; exact said rfl
  | serve => nx h; nx h; cases h; exact said rfl
  | answer => nx h; nx h; nx h; nx h; nx h; cases h; exact said ⟨_, rfl⟩
  | mine => nx h; nx h; split at h <;> cases h; exact said rfl; exact said_block rfl
  | forge => nx h; nx h; cases h; exact said_block rfl
  | offer => nx h; nx h; cases h; exact said rfl
  | deliver _ x => nx h; cases h; obtain ⟨_, e⟩ := chg_eq w [sv x]; rw [e]; exact said rfl
  | credit => nx h; cases h; refine said rfl ?_ ?_ <;> (unfold World.save; dsimp only; split <;> rfl)
  | reveal x => replace h := (ite_none h).2; cases x <;> cases h <;> first | exact said rfl | (split <;> exact said rfl)
  | nop => cases h; exact said rfl
theorem run_snoc (ms : List (Move c)) (m) : run E w (m :: ms).reverse = run E w ms.reverse >>= (step E · m) := by
  simp [run, foldlM_append]
theorem view_K : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → ∀ d ∈ w.view, d.words ⊆ w.K
  | [], _, r => by cases r; exact nofun
  | m :: ms, w, r => by
    rw [run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    obtain ⟨_, d, _, ⟨b, k⟩, _⟩ := step_said s
    rw [b]; exact forall_mem_cons.2 ⟨k, fun d m => (view_K ms ru d m).trans (step_ok (run_inv ru) s).le.K.subset⟩
end
variable {c : Core W} {F F' : Alt c} {B : ParOrders c} {E : Env W} {l : W → W → Bool}
/-- of every reachable world: states follow chains, honest packs hold planned bodies, an id is mined once a branch -/
structure Fine (B : ParOrders c) (w : World (alt c F)) : Prop where
  ok : ∀ n ∈ w.nodes, B.Ok n.chain n.st
  pl : ∀ k, some k ∈ w.packs → k.hon = true → ∀ x ∈ c.packTxs k.pack, (planOf w (c.head x).txid).isSome = true
  tn : ∀ n ∈ w.nodes, (n.exec.map (·.head.txid)).Nodup
theorem step2 (h : Blind F F' E B) {w : World (alt c F)} {w' G G' m} (s : Sim B w w') (i : Inv E w G) (i' : Inv (reE E l) w' G') (f : Fine B w)
    (f' : ∀ v, step E w m = some v → Fine B v) (nd : ∀ p d, m ≠ .reveal (.disk p d)) : OR (Post B) (step E w m) (step (reE E l) w' (reM F' m)) := by
  obtain ⟨X, rfl, t⟩ := s; obtain ⟨kf, pk, dk, rfl⟩ : ∃ kf pk dk, X = tl w kf pk dk := ⟨_, _, _, t.tl⟩
  cases m with
  | plan => exact s_plan h t .. | part => exact s_part h t .. | join => exact s_join h t .. | press => exact s_press h t ..
  | pressX => exact s_pressX h t .. | prove => exact s_prove h t i i' .. | job => exact s_job h t .. | send => exact s_send h t i i' ..
  | agg => exact s_agg h t i i' .. | ask => exact s_ask h t .. | serve => exact s_serve h t .. | answer => exact s_answer h t i i' ..
  | mine => exact s_mine h t i i' f.ok _ _ f.pl fun v e => (f' v e).tn | forge => exact s_forge h t i i' f.ok ..
  | offer => exact s_offer h t i i' .. | deliver => exact s_deliver h t .. | credit => exact s_credit h t ..
  | reveal x => exact s_reveal h t x fun p d e => nd p d (e ▸ rfl) | nop => exact s_nop h t
theorem runsBlind (h : Blind F F' E B) (fine : ∀ ms w, run E (World.start (alt c F)) ms = some w → Fine B w) :
    ∀ (ms : List (Move (alt c F))) w, run E (World.start _) ms.reverse = some w → (∀ p d, .reveal (.disk p d) ∉ w.ev) → (∀ d ∈ w.view.tail, d.Cl B.Q) →
    ∃ w', run (reE E l) (World.start _) (ms.map (reM F')).reverse = some w' ∧ Post B w w'
  | [], _, r, _, _ => by
    cases r
    exact ⟨_, rfl, rfl, rfl, .nil, fun _ => rfl, fun _ => .of rfl (fun _ => .rfl) .nil .nil nofun (all_one nofun) ⟨nofun, nofun, nofun⟩⟩
  | m :: ms, w, r, nd, cl => by
    have r0 := r; rw [run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    obtain ⟨e, d, a, ⟨b, _⟩, t⟩ := step_said s
    rw [a] at nd; rw [b] at cl
    obtain ⟨u', ru', p⟩ := runsBlind h fine ms u ru (fun p d m => nd p d (.tail _ m)) fun d m => cl d (mem_of_mem_tail m)
    obtain ⟨w', s', p'⟩ := (step2 h (p.sim fun d m => cl d (mem_of_mem_head? m)) (run_inv ru) (run_inv ru') (fine _ _ ru)
      (fun v q => fine _ v (by rw [run_snoc, ru]; exact q)) (by
        rintro p d rfl; refine nd p d ?_; cases e <;> cases t; exact .head _)).left s
    exact ⟨w', by rw [map_cons, run_snoc, ru']; exact s', p'⟩
@[reducible] def self (c : Core W) : Alt c := ⟨c.apply, c.R, c.accept, c.part, c.prove, c.job, c.ask, c.store, c.agg, c.mkBlk⟩
theorem runsSelf {c' : Core W} (e : c' = alt c F') (h : Blind (self c) F' E B) (fine : ∀ ms w, run E (World.start c) ms = some w → Fine (F := self c) B w)
    {ms w} (r : run E (World.start c) ms = some w) (nd : noDisk w.ev.reverse = true) (cl : ∀ d ∈ w.view.tail, d.Cl B.Q) :
    ∃ ms' w', run (reE E l) (World.start c') ms' = some w' ∧ w'.ev = w.ev ∧ ms'.map Move.disk = ms.map Move.disk ∧ ms'.map Move.input = ms.map Move.input ∧
      (∀ mde, fair mde w' = fair mde w) ∧ w'.view.tail = w.view.tail ∧ F2 WEq w.view w'.view := by
  subst e
  obtain ⟨w', r', p⟩ := runsBlind (l := l) h fine ms.reverse w (by rw [reverse_reverse]; exact r) (fun p d m => nomatch all_eq_true.1 nd _ (mem_reverse.2 m)) cl
  rw [← map_reverse, reverse_reverse] at r'
  refine ⟨_, w', r', p.ev, ?_, ?_, p.fair, p.tail, p.view⟩ <;> rw [map_map] <;> congr 1 <;> funext m <;> cases m <;> krfl
end DevicePrivacy.LedgerRules.Criterion.TwoOrders
