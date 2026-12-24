import Potluck.Threshold.SeedDefs
/-! Hop 2: the relation between Game 1 and `outer` over `mid`. -/
namespace Faest
open Prog hiding pure bind
namespace Thr.Seeds
open Group
variable {G : Group} {α β : Type} (E : Env G)

theorem lookup_ite [BEq α] [LawfulBEq α] [DecidableEq α] (a k : α) (v : β) (l : List (α × β)) :
    ((k, v) :: l).lookup a = if a = k then some v else l.lookup a := by
  rw [List.lookup_cons]; split <;> simp_all

theorem lookup_mem [BEq α] [LawfulBEq α] {a : α} {v : β} {l : List (α × β)} (h : l.lookup a = some v) : (a, v) ∈ l := by
  obtain ⟨l1, l2, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

/-- The expectation of lazy uniform sampling. -/
def lz [BEq α] [Enum β] (x : α) (t : List (α × β)) (F : β × List (α × β) → Rat) : Rat :=
  (t.lookup x).elim (avg fun b => F (b, (x, b) :: t)) fun b => F (b, t)

theorem ex_lazily [BEq α] [Enum β] {p : (S : Sig) → Prog S β} (h : Samples p) (H : Query → G.C.Ans) (x : α) (t F) :
    ex H (lazily (p G.C.O) x t) F = lz x t F := by
  unfold lazily lz
  cases t.lookup x <;> simp only [bind_eq, pure_eq, ex_bind, ex_pure, h.ex, Option.elim]

theorem X_lazily [BEq α] [Enum β] {p : (S : Sig) → Prog S β} (h : Samples p) (x : α) (t c F) :
    X E (lazily (p G.MidApi) x t) c F = lz x t (F · c) := by
  unfold lazily lz
  cases t.lookup x <;> simp only [bind_eq, pure_eq, X_bind, X_pure, X_samples E h, Option.elim]

theorem lz_le {γ : Type} [BEq α] [BEq γ] [Enum β] {x : α} {y : γ} {t : List (α × β)} {u F1 F2} (h : t.lookup x = u.lookup y)
    (h1 : ∀ b, F1 (b, t) ≤ F2 (b, u)) (h2 : ∀ b, F1 (b, (x, b) :: t) ≤ F2 (b, (y, b) :: u)) : lz x t F1 ≤ lz y u F2 := by
  unfold lz; rw [h]
  cases u.lookup y
  · exact avg_mono h2
  · exact h1 _

theorem all_mem {S} [BEq α] [LawfulBEq α] (d : Prog S β) (y : α) (t) : All (fun x => (y, x.1) ∈ x.2) (lazily d y t) := by
  unfold lazily; split
  · next e => exact lookup_mem e
  · exact all_any fun _ => List.mem_cons_self

/-- The mask table of Game 1 is that of `outer` together with the edges. -/
def MR (m1 m2 : G.MaskTable) (ed : Edges G) : Prop := ∀ r ij key, m1.lookup (r, ij, key) =
  if IsKey E.keys ij key then ed.lookup (r, ij) else m2.lookup (r, ij, key)

theorem edge_le {m1 m2 ed} (h : MR E m1 m2 ed) {r ij key} (hk : IsKey E.keys ij key) {F1 F2}
    (hF : ∀ w m1 ed, MR E m1 m2 ed → F1 (w, m1) ≤ F2 (w, ed)) :
    ex E.H (lazily (vec GF.random _) (r, ij, key) m1) F1 ≤ ex E.H (lazily (vec GF.random _) (r, ij) ed) F2 := by
  rw [ex_lazily ((samples_random _).vec _), ex_lazily ((samples_random _).vec _)]
  refine lz_le ((h _ _ _).trans (ite_eq_left hk)) (fun _ => hF _ _ _ h) fun w => hF _ _ _ fun r' ij' key' => ?_
  rw [lookup_ite, lookup_ite]
  by_cases he : (r', ij', key') = (r, ij, key)
  · cases he; rw [ite_eq_left rfl, ite_eq_left hk, ite_eq_left rfl]
  · rw [ite_eq_right he, h r' ij' key']
    exact ite_congr rfl (fun hk' => (ite_eq_right fun e => he (by cases e; rw [hk.2, hk'.2])).symm) fun _ => rfl

theorem junk_le {m1 m2 ed} (h : MR E m1 m2 ed) {r ij key} (hk : ¬ IsKey E.keys ij key) {c F1 F2}
    (hF : ∀ w m1 m2, MR E m1 m2 ed → F1 (w, m1) ≤ F2 (w, m2) c) :
    ex E.H (lazily (vec GF.random _) (r, ij, key) m1) F1 ≤ X E (lazily (vec GF.random _) (r, ij, key) m2) c F2 := by
  rw [ex_lazily ((samples_random _).vec _), X_lazily E ((samples_random _).vec _)]
  refine lz_le ((h _ _ _).trans (ite_eq_right hk)) (fun _ => hF _ _ _ h) fun w => hF _ _ _ fun r' ij' key' => ?_
  rw [lookup_ite, lookup_ite]
  by_cases he : (r', ij', key') = (r, ij, key)
  · cases he; rw [ite_eq_left rfl, ite_eq_right hk, ite_eq_left rfl]
  · rw [ite_eq_right he, ite_eq_right he]; exact h _ _ _

theorem isKey_pair (keys : G.PairKeys) (i j) : IsKey keys (G.pair i j) (G.pairKey keys i j) := by
  have h : (G.pair i j).1 ≤ (G.pair i j).2 := by
    unfold pair; split; assumption; exact Nat.le_of_not_le ‹_›
  exact ⟨h, congrArg (fun p : G.Party × G.Party => keys[p.1][p.2])
    (show G.pair (G.pair i j).1 (G.pair i j).2 = G.pair i j from ite_eq_left h).symm⟩

theorem edges_le {m1 m2 ed} (h : MR E m1 m2 ed) {r i} (js) {F1 F2}
    (hF : ∀ w m1 ed, MR E m1 m2 ed → F1 (w, m1) ≤ F2 (w, ed)) :
    ex E.H (G.masksOf E.keys r i js m1) F1 ≤ ex E.H (edgesOf G r i js ed) F2 := by
  induction js generalizing m1 ed F1 F2 with
  | nil => exact hF _ _ _ h
  | cons j js ih =>
    simp only [masksOf, edgesOf, bind_eq, pure_eq, ex_bind, ex_pure]
    exact edge_le E h (isKey_pair _ i j) fun w m1 ed h => ih h fun ws m1 ed h => hF _ _ _ h

/-- The table of Game 1 also holds the coins of the live sessions. -/
def TR (live : List G.Sid) (seeds : SeedList G) (ses : List (Sid G × G.C.Presig × Vector (Coins G) G.n))
    (t1 t2 : G.Table) : Prop :=
  ∀ sid (p : G.Party) κ, t1.lookup (sid, p, κ) =
    if sid ∈ live ∧ ((sid, p), κ) ∈ seeds then some ((ses.lookup sid).elim G.noCoins (·.2[p])) else t2.lookup (sid, p, κ)

theorem expand_le {live seeds coins} {t1 t2 : G.Table} (h : TR live seeds coins t1 t2) {sid p κ}
    (hn : ¬ (sid ∈ live ∧ ((sid, p), κ) ∈ seeds)) {c F1 F2}
    (hF : ∀ x t1 t2, TR live seeds coins t1 t2 → F1 (x, t1) ≤ F2 (x, t2) c) :
    ex E.H (lazily G.randomCoins (sid, p, κ) t1) F1 ≤ X E (lazily G.randomCoins (sid, p, κ) t2) c F2 := by
  rw [ex_lazily samples_coins, X_lazily E samples_coins]
  refine lz_le ((h _ _ _).trans (ite_eq_right hn)) (fun _ => hF _ _ _ h) fun x => hF _ _ _ fun sid' p' κ' => ?_
  rw [lookup_ite, lookup_ite]
  by_cases he : (sid', p', κ') = (sid, p, κ)
  · cases he; simp only [hn, ↓reduceIte]
  · rw [ite_eq_right he, ite_eq_right he]; exact h _ _ _

theorem expandAll_le {live seeds coins} {sid : G.Sid} (hn : sid ∉ live) {κ c F1 F2}
    (hF : ∀ x t1 t2, TR live seeds coins t1 t2 → F1 (x, t1) ≤ F2 (x, t2) c) (ps : List G.Party) :
    ∀ cs {t1 t2}, TR live seeds coins t1 t2 →
      ex E.H (G.expandAll sid κ ps cs t1) F1 ≤ X E (G.expandAll sid κ ps cs t2) c F2 := by
  induction ps with
  | nil => exact fun cs _ _ h => hF _ _ _ h
  | cons p ps ih =>
    intro cs t1 t2 h
    rw [expandAll_cons, expandAll_cons, ex_bind, X_bind]
    exact expand_le E h (fun x => hn x.1) fun x t1 t2 h => ih _ h

/-- The result of `expandAll` on new points whose values are `v`. -/
def fill (sid : G.Sid) (κ : Vector G.Seed G.n) (v : Vector (Coins G) G.n) :
    List G.Party → Vector (Coins G) G.n → G.Table → Vector (Coins G) G.n × G.Table
  | [], cs, tb => (cs, tb)
  | p :: ps, cs, tb => fill sid κ v ps (cs.set p v[p]) (((sid, p, κ[p]), v[p]) :: tb)

theorem get_set {n} (v : Vector α n) (p o : Fin n) (a : α) : (v.set p a)[o] = if o = p then a else v[o] := by
  simp only [Fin.getElem_fin, Vector.getElem_set, Fin.ext_iff, eq_comm (a := o.val)]

theorem fill_set (sid : G.Sid) (κ) (v : Vector (Coins G) G.n) {p : G.Party} (a) {ps} (h : p ∉ ps) (cs tb) :
    fill sid κ (v.set p a) ps cs tb = fill sid κ v ps cs tb := by
  induction ps generalizing cs tb with
  | nil => rfl
  | cons o ps ih =>
    simp only [fill]
    rw [ih fun x => h (List.mem_cons_of_mem _ x), get_set, ite_eq_right fun (e : o = p) => h (e ▸ List.mem_cons_self)]

theorem fill_fst (sid : G.Sid) (κ v ps cs tb) :
    (fill sid κ v ps cs tb).1 = Vector.ofFn fun p : G.Party => if p ∈ ps then v[p] else cs[p] := by
  induction ps generalizing cs tb with
  | nil => simp [fill]
  | cons o ps ih =>
    rw [fill, ih]; congr 1; funext p
    rw [get_set]
    by_cases h : p = o <;> simp [h]

theorem fill_snd (sid : G.Sid) (κ v ps cs tb sid') (p : G.Party) (x) : (fill sid κ v ps cs tb).2.lookup (sid', p, x) =
    if sid' = sid ∧ p ∈ ps ∧ x = κ[p] then some v[p] else tb.lookup (sid', p, x) := by
  induction ps generalizing cs tb with
  | nil => simp [fill]
  | cons o ps ih =>
    rw [fill, ih, lookup_ite]
    by_cases h : p = o
    · subst h; by_cases h1 : sid' = sid <;> by_cases h2 : x = κ[p.val] <;> simp [h1, h2]
    · simp [h]

theorem expandAll_new (H : Query → G.C.Ans) (sid : G.Sid) (κ : Vector G.Seed G.n) {ps : List G.Party} (hn : ps.Nodup)
    (cs) {tb : G.Table} (h : ∀ p ∈ ps, tb.lookup (sid, p, κ[p]) = none) (F) :
    ex H (G.expandAll sid κ ps cs tb) F = avg fun v => F (fill sid κ v ps cs tb) := by
  induction ps generalizing cs tb with
  | nil => exact (avg_const (F (cs, tb))).symm
  | cons p ps ih =>
    obtain ⟨hp, hn⟩ := List.nodup_cons.1 hn
    rw [expandAll_cons, lazily, h p List.mem_cons_self, avg_set p, avg_comm]
    simp only [bind_eq, pure_eq, ex_bind, ex_pure, samples_coins.ex, fill, fill_set _ _ _ _ hp, get_set, ↓reduceIte]
    refine avg_congr fun a => ih hn _ fun o ho => ?_
    rw [lookup_ite, ite_eq_right fun (e : (sid, o, κ[o]) = (sid, p, κ[p])) => hp ((show o = p from congrArg (·.2.1) e) ▸ ho)]
    exact h o (List.mem_cons_of_mem _ ho)

inductive Rel : State G → Outer G → Mid G → Prop
  | mk {cor t1 m1 seen seeds ses votes signed t2 m2 live ed} (wf : WF ⟨cor, t2, m2, seen, seeds, live⟩)
    (table : TR live seeds ses t1 t2) (masks : MR E m1 m2 ed) (dead : ∀ sid, sid ∉ live → ses.lookup sid = none) :
    Rel ⟨cor, t1, m1, seen, seeds, ses, votes, signed⟩ ⟨cor, t2, m2, seen, seeds, live⟩ ⟨⟨cor, ses, signed⟩, votes, ed⟩

theorem rel_init : Rel E {} {} {} := .mk wf_init (fun _ _ _ => by simp) (fun _ _ _ => by simp) fun _ _ => rfl

theorem TR.fail {live seeds ses} {t1 t2 : G.Table} (h : TR live seeds ses t1 t2) {sid} (hl : sid ∉ live) (cor κ) :
    TR live (drawn cor sid κ ++ seeds) ses t1 t2 := by
  intro x p y
  rw [h x p y]
  by_cases hx : x ∈ live
  · have hne : x ≠ sid := fun e => hl (e ▸ hx)
    simp only [List.mem_append, mem_drawn, hne, false_and, false_or]
  · simp only [hx, false_and]

theorem fill_honest (sid : G.Sid) (κ v cor cs tb) : (fill sid κ v (honest cor sid) cs tb).1 =
    Vector.ofFn fun i : G.Party => if i ∈ sid.signers ∧ i ∉ cor then v[i] else cs[i] := by
  rw [fill_fst]; congr 1; funext i; simp

theorem TR.pass {live seeds ses} {t1 t2 : G.Table} (h : TR live seeds ses t1 t2) {sid} (hl : sid ∉ live)
    (hs : ∀ p y, ((sid, p), y) ∉ seeds) (cor κ v cs pre) :
    TR (sid :: live) (drawn cor sid κ ++ seeds) ((sid, pre, (fill sid κ v (honest cor sid) cs t1).1) :: ses)
      (fill sid κ v (honest cor sid) cs t1).2 t2 := by
  intro x p y
  rw [fill_snd, h x p y, lookup_ite, fill_fst]
  simp only [List.mem_append, List.mem_cons, mem_drawn]
  generalize honest cor sid = hon
  by_cases he : x = sid
  · subst he
    by_cases hp : p ∈ hon <;> simp [hl, hs, hp]
  · simp [he]

end Thr.Seeds
end Faest
