import LargeTables.Proof.Join.Blank.Plan

/-! # Turns under fixed oracles, in closed form -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over

theorem fixed_serve {Z Q σ α : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg (PMF.bind l) (funext fun b => ih b s)
  | ask x f ih => exact (fixed_bind g (k x s) _).trans (congrArg (PMF.bind _) (funext fun r => ih r.1 r.2))
theorem lawWith_each {Q σ α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) : ∀ {n : ℕ} (f : Fin n → Prog Q R α) (v : Fin n → α),
    (∀ i, lawWith h (f i) s = .pure (v i, s)) → lawWith h (each n f) s = .pure (v, s)
  | 0, _, v, _ => by rw [Subsingleton.elim v Fin.elim0]; rfl
  | n + 1, f, v, e => by
    rw [each, lawWith_seq, e 0, PMF.pure_bind, lawWith_seq, lawWith_each h s _ (fun i => v i.succ) fun i => e i.succ, PMF.pure_bind]
    exact congrArg (fun y => PMF.pure (y, s)) (Fin.cons_self_tail v)

namespace Case
variable (c : Case) (M : Mode c.F)
abbrev St := c.F.Home × c.F.setting.Func
/-- The fixed values of H' and of the oracles of key generation. -/
def prime (z : c.F.setting.Hash) : Hash.Ans _ z := c.g (.inl (.inl (.inl (.inl z))))
def keys (z : c.F.Table) : z.Val := c.g (.inl (.inl (.inr z)))
theorem keys_weights (d) : c.keys (.weights d) = c.W d := rfl
def play (x : Move' c.F) (s : c.St) : PMF (x.Ans × c.St) := fixed c.g (playedO c.C c.C' c.N c.X M x s)
def wired (l : List (Wire.Turn c.F.rings)) (w : Wire.Stock c.F.rings) : PMF (Wire.Stock c.F.rings) := fixed c.g (wiredAll c.C c.C' c.N c.ν c.key l w)
def wiredOne (x : Wire.Turn c.F.rings) (w : Wire.Stock c.F.rings) : PMF (x.Reply × Wire.Stock c.F.rings) := fixed c.g (wiredO c.C c.C' c.N c.ν c.key x w)
theorem wired_nil (w) : c.wired [] w = .pure w := rfl
theorem wired_cons (x l w) : c.wired (x :: l) w = (c.wiredOne x w).bind fun r => c.wired l r.2 := fixed_bind ..
/-- A call of the copy. -/
def copy (z : c.F.setting.Both) (f : c.F.setting.Func) : PMF (Both.Ans _ z × c.F.setting.Func) := fixed c.g (copyBy c.C c.C' c.X M.change z f)
/-- The host of the code of a turn. -/
def host : (z : ((c.F.setting.Both ⊕ Bytes) ⊕ c.F.Table) ⊕ Wire.Table c.F.rings) → c.F.setting.Func →
    PMF (Two (Two (Two (Both.Ans _) fun _ => Out) Table.Val) Wire.Table.Val z × c.F.setting.Func)
  | .inl (.inl (.inl z)), f => c.copy M z f | .inl (.inl (.inr z)), f => .pure (c.g (.inl (.inl (.inl (.inr z)))), f)
  | .inl (.inr z), f => .pure (c.keys z, f) | .inr z, f => .pure (c.g (.inr z), f)
theorem play_eq (x : Move' c.F) (s : c.St) : c.play M x s = (lawWith (c.host M)
    (Frame.turn c.C c.C' c.N c.F.runPorts M.dealt M.matrix M.own (M.last s) (fun _ => pure 0) x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [play, playedO, fixed_map, served, fixed_serve]
  congr 2; funext z f
  rcases z with ((z | z) | z) | z
  · rfl
  all_goals exact (fixed_map ..).trans (PMF.pure_map ..)
theorem fixed_prime {α : Type} (x : c.F.setting.Code α) : fixed c.g (onPrime x) = fixed c.prime x := fixed_via _ _ _ (fun _ => rfl) x
theorem copy_user (z f) : c.copy M (.inl z) f = fixed c.prime (user c.C c.X.profile z f) := c.fixed_prime _
theorem host_port (z : c.F.setting.Both) (f) : lawWith (c.host M) (port (call z)) f = c.copy M z f := by
  show lawWith _ (Prog.bind (call _) _) _ = _
  exact (lawWith_call_seq ..).trans (PMF.bind_pure _)
theorem host_look (z : c.F.Table) (f) : lawWith (c.host M) (Frame.look z) f = .pure (c.keys z, f) := lawWith_call ..
/-- The MACs of a list toward j or from j. -/
def tags (z : c.p.Party → c.F.Table) (v : (i : c.p.Party) → (z i).Val → c.F.Mac) (j : c.p.Party) (i : c.p.Party) : c.F.Mac :=
  if i ∈ c.Cᶜ.erase j then v i (c.keys (z i)) else 0
def macsFrom (l : c.F.Label) (j : c.p.Party) (y : c.F.Entries) (i : c.p.Party) : c.F.Mac := if i ∈ c.Cᶜ.erase j then c.keys (.mac l j i y) else 0
def macsTo (l : c.F.Label) (j : c.p.Party) (y : c.p.Party → c.F.Entries) (i : c.p.Party) : c.F.Mac :=
  if i ∈ c.Cᶜ.erase j then c.keys (.mac l i j (Entries.at y (.inl i))) else 0
/-- Holder j sends a list. -/
def listing (h : c.F.Home) (j : c.p.Party) (l : c.F.Label) (o₁ o₂ : c.F.setting.Outs) (y : c.F.Entries) : Option c.F.Sent × c.F.Home :=
  (some (y, c.macsFrom l j y), h.at j (.listed l o₁ o₂ y))
theorem host_list (h : c.F.Home) (j l o₁ o₂ y f) : lawWith (c.host M) (h.list c.C j l o₁ o₂ y) f = .pure (c.listing h j l o₁ o₂ y, f) := by
  rw [Home.list, lawWith_seq, lawWith_each _ f _ (c.macsFrom l j y), PMF.pure_bind]; · rfl
  intro i; unfold macsFrom; split_ifs; exacts [c.host_look M _ f, rfl]

/-! ## The code of the game on the copy -/
theorem play_draw (j) (s : c.St) : c.play M (.draw j) s = if j ∉ c.C ∧ s.2.ready then (unif c.F.Dg).map fun a =>
    (some a, { s.1 with salts := update s.1.salts j (s.1.salts j + 1) }, { s.2 with salts := s.2.salts.draw j a }) else .pure (none, s) := by
  rw [play_eq]; simp only [Frame.turn, runPorts]
  rw [map_eq_pure_bind, lawWith_seq, host_port, copy_user, user]
  split_ifs
  · rw [fixed_map, fixed_sample]; simp [PMF.map_bind, PMF.bind_map, PMF.map, comp_def, lawWith_pure]
  · simp [fixed_pure, PMF.pure_map, lawWith_pure]
/-- A start with these private values. -/
def started (j : c.p.Party) (x : c.F.Order × (c.p.Party → c.F.Dg)) (next : c.F.Stage) (a : c.F.setting.Priv) (s : c.St) : Option (c.F.Dg × ℕ) × c.St :=
  match c.X.profile (.inl x) with
  | none => (none, s)
  | some y => if s.2.salts.newest j = some (y.salt j) ∧ ∀ ρ w, (y.prog.given j s.2.store (s.2.held j) ρ w).isSome then
      let rid : c.F.Dg := c.prime (.name (.inl x)); let B := (s.2.records rid).getD { x := .inl x, prog := y.prog }
      if B.x = .inl x ∧ B.priv j = none then
        (some (rid, s.2.salts.count j), { s.1.at j next with runs := put (G := c.F.setting) s.1.runs j (s.1.salts j) (some x.1) }, joinedAt s.2 j rid B a)
      else (none, s.1, { s.2 with salts := s.2.salts.spend j })
    else (none, s)
theorem play_start (j x) (s : c.St) : c.play M (.start j x) s = match (s.1.stage j).next x.1 with
    | some next => if M.dealt.isSome ∧ x.1 = .first then .pure (none, s) else (if x.1 = .first then M.own j else .pure 0).map (c.started j x next · s)
    | none => .pure (none, s) := by
  rw [play_eq]; simp only [Frame.turn, runPorts]
  cases (s.1.stage j).next x.1 with
  | none => exact PMF.pure_map ..
  | some next =>
    simp only; split_ifs with h₁ h₂
    · exact PMF.pure_map ..
    all_goals
      rw [lawWith_seq]
      first | rw [lawWith_sample, PMF.bind_map, PMF.map_bind] | rw [lawWith_pure, PMF.pure_bind, PMF.pure_map]
      first | refine congrArg (PMF.bind _) (funext fun a => ?_) | skip
      simp only [comp]
      rw [lawWith_seq, host_port, copy_user]
      simp only [user, started]
      cases c.X.profile (.inl x) with
      | none => simp [fixed_pure, lawWith_pure, PMF.pure_map]
      | some y =>
        simp only; split_ifs with h₃ h₄
        · rw [fixed_map, fixed_call, PMF.pure_map, if_pos h₄, PMF.pure_bind, lawWith_pure, PMF.pure_map]; rfl
        · rw [fixed_map, fixed_call, PMF.pure_map, if_neg h₄, PMF.pure_bind, lawWith_pure, PMF.pure_map]; rfl
        · simp [fixed_pure, lawWith_pure, PMF.pure_map]
theorem play_weights (d) (s : c.St) : c.play M (.weights d) s = .pure (c.W d, s) := by
  rw [play_eq]; simp only [Frame.turn]; rw [map_eq_pure_bind, lawWith_seq, host_look]; simp [PMF.pure_map, lawWith_pure, keys_weights]
theorem play_matrix (s : c.St) : c.play M .matrix s = .pure (if s.1.seeded then some M.matrix else none, s) := by
  rw [play_eq]; exact PMF.pure_map ..
theorem play_engine (z) (s : c.St) : c.play M (.engine z) s = (c.copy M (.inr z) s.2).map fun r => (r.1, s.1, r.2) := by
  rw [play_eq]; simp only [Frame.turn, runPorts]
  rw [map_eq_pure_bind, lawWith_seq, host_port]; simp [PMF.map_bind, PMF.map, lawWith_pure, comp_def]
/-- A collected result. -/
def gathered (j : c.p.Party) (n : ℕ) (s : c.St) : Option c.F.Sent × c.F.Home := match s.1.runs j n, s.2.passed j n with
  | some o, some d => (match o, s.1.stage j with
    | .first, .joined => c.listing s.1 j { number := 1, first := d } (s.2.outs j d) (fun _ _ => none) (firstList (s.2.outs j d))
    | .second .., .second l o₁ => c.listing s.1 j { l with number := 2, second := some d } o₁ (s.2.outs j d) (secondList o₁ (s.2.outs j d) (c.W d))
    | _, .stored _ => (none, collected c.C c.N s.1 j n o d (s.2.outs j d))
    | _, _ => (none, s.1))
  | _, _ => (none, s.1)
theorem play_collect (j n) (s : c.St) : c.play M (.collect j n) s = .pure ((c.gathered j n s).1, (c.gathered j n s).2, s.2) := by
  rw [play_eq]; simp only [Frame.turn, runPorts, gathered]
  cases s.1.runs j n with
  | none => exact PMF.pure_map ..
  | some o =>
    simp only [Option.elim]
    rw [lawWith_seq, host_port, copy_user, user, fixed_pure, PMF.pure_bind]
    cases s.2.passed j n with
    | none => exact PMF.pure_map ..
    | some d =>
      simp only [Option.map]
      cases o <;> cases s.1.stage j <;> simp only <;>
        first | exact PMF.pure_map .. | (rw [host_list]; exact PMF.pure_map ..) | (rw [lawWith_seq, host_look, PMF.pure_bind, host_list]; exact PMF.pure_map ..)
/-- The reply to a list. -/
def taken (j : c.p.Party) (sum : c.F.Mac) (y : c.p.Party → c.F.Entries) (s : c.St) : Option c.F.Sent × c.F.Home := match s.1.stage j with
  | .listed l o₁ o₂ own => let v := fun a => Entries.at y (.inr a)
    if Entries.at y (.inl j) ≠ own ∨ sum ≠ ∑ i, c.macsTo l j y i then (none, s.1.at j .stopped)
    else if l.number = 1 then (none, s.1.at j (if ∃ i, (opened v).number i = 2 ^ 64 - 1 then .stopped else .opened (nextLabel l v) o₁ (opened v)))
    else if l.number = 2 then (if Passes v (opened (l.shown.headD v)) then c.listing { s.1 with seeded := True } j (nextLabel l v) o₁ o₂ (thirdList o₁)
      else (none, s.1.at j .stopped))
    else if l.number = 3 then c.listing s.1 j (nextLabel l v) o₁ o₂ (M.last s o₂ j)
    else (none, storedAt s.1 j l.first ((seedOf (l.shown.getLastD v), M.matrix), imageOf v) (keyOf o₁ o₂))
  | _ => (none, s.1)
theorem play_take (j sum y) (s : c.St) : c.play M (.take j sum y) s = .pure ((c.taken M j sum y s).1, (c.taken M j sum y s).2, s.2) := by
  rw [play_eq]; simp only [Frame.turn, taken]
  cases s.1.stage j with
  | listed l o₁ o₂ own =>
    simp only
    rw [lawWith_seq, lawWith_each _ _ _ (c.macsTo l j y), PMF.pure_bind]
    · simp only; split_ifs <;> first | exact PMF.pure_map .. | (rw [host_list]; exact PMF.pure_map ..)
    · intro i; unfold macsTo; split_ifs; exacts [c.host_look M _ _, rfl]
  | _ => exact PMF.pure_map ..
/-- The digest after these replies. -/
def chained : List c.F.setting.Pub → ℕ → c.F.Dg → c.F.Dg
  | [], _, d => d
  | e :: l, r, d => chained l (r + 1) (c.prime (.chain r d e) : c.F.Dg × c.F.setting.Coins).1
theorem fixed_descend : ∀ e r d, fixed c.prime (descend e r d) = .pure (c.chained e r d)
  | [], _, _ => rfl
  | _ :: l, r, _ => by rw [descend, fixed_bind, fixed_call, PMF.pure_bind]; exact fixed_descend l (r + 1) _
/-- The change at the first pass of a first batch. -/
def settled (f : c.F.setting.Func) (i : c.p.Party) (n : ℕ) (f' : c.F.setting.Func) : c.F.setting.Func := match f'.passed i n with
  | some d => if f.made d = none ∧ orderOf f i n = some .first then M.change f' d else f'
  | none => f'
theorem copy_pass (i n e a y) (f : c.F.setting.Func) : c.copy M (.inr (.pass i n e a y)) f = PMF.map (fun f' => ((), c.settled M f i n f'))
    (match f.joined i n, (f.joined i n).bind f.records with
    | some rid, some B => if f.passed i n = none ∧ ∀ j ∉ c.C, (B.priv j).isSome then
        let d := c.chained e 0 rid
        if B.first = some d then .pure { f with passed := put f.passed i n (some d) }
        else if B.first = none ∧ f.made d = none ∧ B.prog.Within a then
          B.prog.pieces.map fun piece => firstAt f i n rid d B (B.prog.outs c.C' (valuesOf c.C' f B piece a) y)
        else .pure f
      else .pure f
    | _, _ => .pure f) := by
  rw [copy, copyBy, fixed_map, fixed_prime]
  refine (congrArg (PMF.map · _) (funext fun r => ?_ : _ = (fun f' => ((), c.settled M f i n f')) ∘ Prod.snd)).trans ?_
  · simp only [comp, settled]; cases r.2.passed i n <;> simp only; split_ifs <;> rfl
  rw [← PMF.map_comp]; congr 1
  simp only [adversary]
  cases f.joined i n with
  | none => exact PMF.pure_map ..
  | some rid =>
    cases (some rid).bind f.records with
    | none => exact PMF.pure_map ..
    | some B =>
      simp only; split_ifs with h₁ h₂ h₃
      · rw [fixed_bind, fixed_descend, PMF.pure_bind, if_pos h₂]; exact PMF.pure_map ..
      · rw [fixed_bind, fixed_descend, PMF.pure_bind, if_neg h₂, if_pos h₃, fixed_map, fixed_sample, PMF.map_comp]; rfl
      · rw [fixed_bind, fixed_descend, PMF.pure_bind, if_neg h₂, if_neg h₃]; exact PMF.pure_map ..
      · exact PMF.pure_map ..

/-! ## Turns -/
theorem turn_collect (j n) (u : Right c.F) : c.turn M (.collect j n) u = (c.wired (holds u.1 j n) u.2).map fun w =>
    ((c.gathered j n u.1).1, ((c.gathered j n u.1).2, u.1.2), w) := by
  rw [turn, Over.right, fixed_bind]; simp only [fixed_map]
  exact congrArg _ (funext fun w => (congrArg _ (c.play_collect M j n u.1)).trans (PMF.pure_map ..))
/-- The turn on messages that a stored key makes. -/
def shares (f : c.F.setting.Func) : c.F.Stage → c.F.Stage → List (Wire.Turn c.F.rings)
  | .listed l .., .stored _ => [.share fun i => keyOf (f.outs i l.first) (f.outs i (l.second.getD l.first))]
  | _, _ => []
theorem turn_take (j a y) (u : Right c.F) : c.turn M (.take j a y) u = (c.wired (c.shares u.1.2 (u.1.1.stage j) ((c.taken M j a y u.1).2.stage j)) u.2).map fun w =>
    ((c.taken M j a y u.1).1, ((c.taken M j a y u.1).2, u.1.2), w) := by
  rw [turn, Over.right, fixed_bind]
  refine (congrArg (PMF.bind · _) (c.play_take M j a y u.1)).trans ?_
  rw [PMF.pure_bind, fixed_map]; simp only
  generalize (c.taken M j a y u.1).2.stage j = z
  cases u.1.1.stage j <;> cases z <;> rfl
theorem turn_engine (z) (u : Right c.F) : c.turn M (.engine z) u = (c.copy M (.inr z) u.1.2).map fun r => (r.1, (u.1.1, r.2), u.2) := by
  have : c.turn M (.engine z) u = (c.play M (.engine z) u.1).map fun o => (o.1, o.2, u.2) := fixed_map ..
  rw [this, play_engine, PMF.map_comp]; rfl
theorem turn_start (j x) (u : Right c.F) : c.turn M (.start j x) u = (c.play M (.start j x) u.1).map fun o => (o.1, o.2, u.2) := fixed_map ..
theorem turn_draw (j) (u : Right c.F) : c.turn M (.draw j) u = (c.play M (.draw j) u.1).map fun o => (o.1, o.2, u.2) := fixed_map ..
/-- The ideal step that takes the points of C' on the key draws nothing. -/
theorem wiredOne_share (y) (w : Wire.Stock c.F.rings) : c.wiredOne (.share y) w = .pure ((), if w.desk.book.key ≠ none ∧ ¬ w.shared then
    { w with shared := True, desk := { w.desk with mine := fun j => { w.desk.mine j with key := Wire.keyPoints c.C' c.key.2 y j } } } else w) := rfl
end Case

end LargeTables.Run.Blank
