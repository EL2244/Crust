import MoulinUnaided.Proof.Whole.Crs.ChainKeep
import MoulinUnaided.Proof.Whole.Crs.ChainPlan
import MoulinUnaided.Proof.Whole.Crs.CoinNameEngine
import MoulinUnaided.Proof.Whole.Crs.Key
import MoulinUnaided.Proof.Whole.Crs.Read
open Common MoulinUnaided.Engine.Shared MoulinUnaided.Whole.CrsLayer.Chain MoulinUnaided.Whole.KeyStore
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg Tab)
open Common.Hop (val)
open Common.Hop (avg_le_avg)
open Shared.Gauss.Tool.Hyb (avg_map avg_bind' avg_mono val_ret val_draw val_pure val_bind val_bind' val_map val_sample)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Reply)
open Moulin.Engine.Maj.Com (val_call)
open MoulinUnaided.Whole.SeedLayer (Taking Narrow)
open MoulinUnaided.Whole.KeyStore (Source Ring Store Covered Suits)
open MoulinUnaided.Whole.KeyStore.Chain (spotOf halfOf Below look_cons)
open MoulinUnaided.Whole.CrsLayer.Chain (Inv Head Level Base keeper head_seen seen_some)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β γ : Type} {D : Finset (Fin 256)} (K : Taking F α) (ρ : Moulin.Engine.Rules G) (k : Supply D G)

abbrev Text := Base K × Written × Chain.Blocks
abbrev textH := Chain.host K ρ (keeper (fun _ => False) G.R k)
abbrev nameH := realH K ρ k timely
def renamed (c : Option Moulin.Engine.Coin) (z : Text K) : (Ground K k × Blocks) × Coins G :=
  (((z.1.1, ((k.1, z.1.2.1.1), c), z.1.2.1.2), z.2), z.1.2.2)
structure Fits (t : Moulin.Engine.Task G) (r : KeyStore.Ring G (ComKeys G)) (r' : KeyStore.Ring G (Slot G)) : Prop where
  source : r'.source = r.source
  name : r.name = r.two
  two : r'.two = (k.1.ring r.source.slot).1
  slot : r'.name = r.source.slot
  four : ∀ i ∈ t.new, r.four i = r'.four i
  make : ∀ b, r.source = .fixed b → b = false ∧ ∃ ρ, t.kind = .make ρ
structure Tie (u : Book G (ComKeys G)) (u' : Book G (Slot G)) (w : Moulin.Engine.World G) : Prop where
  notes : u'.notes = u.notes
  leads : u'.leads = u.leads
  moments : u'.moments = u.moments
  totals : u'.totals = u.totals
  gates : u'.gates = u.gates
  drawn : ∀ c, (u'.drawn.lookup c).map (fun x e => (x e).1) = (u.drawn.lookup c).map fun x e => (x e).1
  rings : ∀ c, u.rings.lookup c = none ∧ u'.rings.lookup c = none ∨
    ∃ r r' j t, u.rings.lookup c = some r ∧ u'.rings.lookup c = some r' ∧ Head w c j t ∧ Fits k t r r'
variable {K ρ k} {u : Book G (ComKeys G)} {u' : Book G (Slot G)} {w w' : Moulin.Engine.World G} {z : Text K} {c : Option Moulin.Engine.Coin}
theorem Tie.mono (h : Tie k u u' w) (l : ∀ c j t, Head w c j t → Head w' c j t) : Tie k u u' w' :=
  ⟨h.notes, h.leads, h.moments, h.totals, h.gates, h.drawn, fun c => (h.rings c).imp_right fun ⟨r, r', j, t, a, b, e, f⟩ =>
    ⟨r, r', j, t, a, b, l _ _ _ e, f⟩⟩
theorem Tie.level (h : Tie k u u' w) (l : Level w w') : Tie k u u' w' := h.mono fun _ _ _ => (l.head ..).2
theorem Tie.rest (h : Tie k u u' w) (s e d j) : u'.rest s e d j = u.rest s e d j := by
  refine sum_congr rfl fun i _ => ?_
  rcases Option.filter _ _ with _ | n
  · rfl
  have := h.drawn n
  simp only [Option.bind_some]
  rcases e1 : u'.drawn.lookup n with _ | x <;> rcases e2 : u.drawn.lookup n with _ | y <;> rw [e1, e2] at this <;>
    first | rfl | exact congrFun (Option.some.inj this) _ | cases this
theorem both {x : Tell F (ComKeys G) Unit} {x' : Call F D} {f : x.Reply → x'.Reply} {c'}
    (e : ∀ φ, avg (nameH K ρ k x' (renamed K k c z)) φ = avg (textH K ρ k x z) fun r => φ (f r.1, renamed K k c' r.2))
    {g : x.Reply → Text K → ℝ≥0∞} {g'} (h : ∀ r ∈ (textH K ρ k x z).support, g r.1 r.2 ≤ g' (f r.1) (renamed K k c' r.2)) :
    val (textH K ρ k) g (call x) z ≤ val (nameH K ρ k) g' (call x') (renamed K k c z) := by
  rw [val_call, val_call, e]
  exact avg_le_avg h
theorem text_look (g) : val (textH K ρ k) g look z = g (Chain.seenOf z.1.1) z := by
  refine (val_call (textH K ρ k) (.move .look) g z).trans ?_
  simp only [textH, Chain.host, Chain.moved, avg_map]
  exact avg_pure ..
theorem name_look (g) : val (nameH K ρ k) g look (renamed K k c z) = g (Chain.seenOf z.1.1) (renamed K k c z) := by
  refine (val_call (nameH K ρ k) (.move .look) g _).trans ?_
  simp only [nameH, realH, step, run, avg_map]
  exact avg_pure ..
abbrev Ends (K : Taking F α) (k : Supply D G) (β : Type) := β × (Ground K k × Blocks) × Coins G → ℝ≥0∞
theorem same_ask (p) (φ : Ends K k (Moulin.Engine.Val G)) : avg (nameH K ρ k (.ask p) (renamed K k c z)) φ =
    avg (textH K ρ k (.ask p) z) fun r => φ (r.1, renamed K k c r.2) := by
  refine (avg_map ..).trans (Eq.symm ((avg_map ..).trans ?_)); rfl
theorem same_block (s) (φ : Ends K k Block) : avg (nameH K ρ k (.block s) (renamed K k c z)) φ =
    avg (textH K ρ k (.block s) z) fun r => φ (r.1, renamed K k c r.2) := by
  refine (avg_map ..).trans (Eq.symm ((avg_map ..).trans ?_)); rfl
theorem same_last (d l l') (φ : Ends K k Unit) : avg (nameH K ρ k (.last d l') (renamed K k c z)) φ =
    avg (textH K ρ k (.last d l) z) fun r => φ (r.1, renamed K k c r.2) := by
  refine (avg_pure ..).trans (Eq.symm ((avg_pure ..).trans ?_)); rfl
theorem same_fix (e d v) (φ : Ends K k Unit) : avg (nameH K ρ k (.fix e d v) (renamed K k c z)) φ =
    avg (textH K ρ k (.fix e d v) z) fun r => φ (r.1, renamed K k (if e = .four then some v.2 else c) r.2) := by
  refine (avg_pure ..).trans (Eq.trans ?_ (avg_pure ..).symm)
  split <;> rfl
theorem same_lead (m : Lead G) (Y v) (h : m.Keys → m.n < G.R) (φ : Ends K k (Moulin.Engine.Piece × LatticeCommit.Bits)) :
    avg (nameH K ρ k (.lead { m with K := Y, made := v }) (renamed K k c z)) φ =
      avg (textH K ρ k (.lead m) z) fun r => φ (r.1, renamed K k c r.2) := by
  simp only [nameH, realH, timely, PMF.pure_bind, write, textH, Chain.host, keeper, if_false, avg_map]
  by_cases q : m.Keys
  · rw [if_pos (by exact q), if_pos q, if_pos (h q), avg_map, avg_map, avg_map]; rfl
  · rw [if_neg (by exact q), if_neg q, avg_pure, avg_pure]
theorem gate_none {E : Moulin.Engine.Face G} {S μ n} {v : E.W} (h : ∀ a ∈ w.runs[n]?, ¬ a.Leads) : answer ρ S μ (.pass n v) w = pure (none, w) := by
  simp only [answer, Moulin.Engine.answer]
  rcases ha : w.runs[n]? with _ | a
  · rfl
  exact if_neg fun q => h a ha q.1
theorem text_ring {s b} (h : z.2.1.1 (spotOf s) = some b) (g) :
    val (textH K ρ k) g (call (Tell.ring s)) z = g (b.keys (halfOf s), b.keys (halfOf s)) z := by
  refine (val_call (textH K ρ k) (.ring s) g z).trans ?_
  cases s <;> simp only [spotOf] at h <;> simp only [textH, Chain.host, keeper, h, Option.elim_some, PMF.pure_map, halfOf] <;>
    exact avg_pure ..
theorem name_ring (s g) (z) : val (nameH K ρ k) g (call (Tell.ring s)) z = g ((k.1.ring s.slot).1, s.slot) z :=
  (val_call (nameH K ρ k) (.ring s) g z).trans (avg_pure ..)
abbrev second : Source → ℕ := fun s => match s with | .string _ n => n | _ => 0
variable {gate : ℕ → ℕ} {t : Moulin.Engine.Task G} {s : Source}
theorem source_make (hs : u.source D gate t = some s) : (∀ b, s = .fixed b → b = false ∧ ∃ ρ, (t.at (second s)).kind = .make ρ) ∧
    (∀ i ∈ t.old, Name.of D (t.at (second s)) i = Chain.wideOf s i) ∧
    ∀ r ∈ t.to, Covered (G := G) D (t.kind matches .hand ..) r := by
  obtain ⟨_ | _ | _⟩ := t <;> simp only [Book.source] at hs
  · split_ifs at hs with a
    cases hs
    exact ⟨fun _ e => by cases e; exact ⟨rfl, _, rfl⟩, fun i hi => if_pos ((mem_filter.1 hi).2 ▸ a), fun _ e => by cases e; exact a⟩
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hs
    exact ⟨nofun, fun i _ => by simp only [Name.of, Moulin.Engine.Task.«at», Moulin.Engine.Task.moment, Nat.unpair_pair]; rfl, nofun⟩
  · split_ifs at hs with a
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hs
    exact ⟨nofun, fun i _ => by simp only [Name.of, Moulin.Engine.Task.«at», Moulin.Engine.Task.moment, Nat.unpair_pair]; rfl, fun _ e => by cases e; exact a⟩
theorem source_set (i : Chain.Inv ρ G.R k u w z.2.1) (hf : z.2.1.2 = false) (hs : u.source D gate t = some s) :
    Below G.R s ∧ ∃ b, z.2.1.1 (spotOf s) = some b := by
  have held {home no} (e : ((u.gates[gate no]?.join.filter (·.1 = home)).map fun y => Source.string y.2.1 y.2.2) = some s) :
      Below G.R s ∧ ∃ b, z.2.1.1 (spotOf s) = some b := by
    obtain ⟨⟨a, x, n⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    have := i.gates a x n (List.mem_of_getElem? (Option.join_eq_some_iff.1 (Option.filter_eq_some_iff.1 e1).1))
    have l : n < G.R := this.1.trans_le (i.moments_le.trans i.cap)
    exact ⟨l, (this.2 hf l).imp fun _ h => h.1⟩
  obtain ⟨_ | _ | _⟩ := t <;> simp only [Book.source] at hs
  · split_ifs at hs
    cases hs
    exact ⟨trivial, _, i.first⟩
  · exact held hs
  · split_ifs at hs
    exact held hs
theorem str_bare {E : Moulin.Engine.Setup} {s : Moulin.Engine.Crs E} (hw : strOf (bareOf s) (widesOf s) = s) {a b : Block} (ha : a.2.2 = bareOf s) :
    a.str (G := G) b = ⟨s.a, s.ka, s.ca, s.cb, s.cm, s.Ae, (a.str (G := G) b).W⟩ ∧ ∀ n g y, raised (widesOf s n g y) = s.W n g y := by
  obtain ⟨y, v, rfl⟩ : ∃ y v, s = strOf y v := ⟨_, _, hw.symm⟩
  rw [bare_str] at ha
  rw [wides_str, str_blocks, ha]
  exact ⟨by simp only [strOf], fun _ _ _ => by simp only [strOf]⟩
variable (hN : Narrow K)
include hN
theorem same_base (y) (φ : Ends K k (Option (F.R y))) : avg (nameH K ρ k (.move (.base (y, none))) (renamed K k c z)) φ =
    avg (textH K ρ k (.move (.base (y, none))) z) fun r => φ (r.1, renamed K k c r.2) := by
  refine (avg_map ..).trans ((kin_run ρ _ hN (kin_base ρ (fun _ => noStr) _ _ y) z.1.2.1 c _).trans
    (Eq.symm ((avg_map ..).trans ((avg_map ..).trans ?_)))); rfl
theorem same_audit (n) (φ : Ends K k (Option (Moulin.Engine.FirstDraws G))) : avg (nameH K ρ k (.move (.audit n)) (renamed K k c z)) φ =
    avg (textH K ρ k (.move (.audit n)) z) fun r => φ (r.1, renamed K k c r.2) := by
  refine (avg_map ..).trans ((kin_run ρ _ hN (kin_audit ρ (fun _ => noStr) _ _ n) z.1.2.1 c _).trans
    (Eq.symm ((avg_map ..).trans ((avg_map ..).trans ?_)))); rfl
theorem same_reply (n r held off)
    (h : ∀ a ∈ z.1.1.runs[n]?, ∀ q, a.wait = some (some .four, q) → (z.1.1.fours.lookup a.dg.near).isSome) (φ : Ends K k (Moulin.Engine.Seen G)) :
    avg (nameH K ρ k (.move (.reply n r held off)) (renamed K k c z)) φ =
      avg (textH K ρ k (.move (.reply n r held off)) z) fun r => φ (r.1, renamed K k c r.2) := by
  refine (avg_map ..).trans ((kin_run ρ _ hN (kin_reply ρ (fun _ => noStr) _ _ n r held off h) z.1.2.1 c _).trans
    (Eq.symm ((avg_map ..).trans ((avg_map ..).trans ?_)))); rfl
theorem same_gate (n v Y i) (h : ∀ a ∈ z.1.1.runs[n]?, a.Leads → Suits a.dg.1 i ∧ ∀ j ∈ a.dg.1.old, Y j = (k.1.ring i).1 j)
    (φ : Ends K k (Option F.T)) : avg (nameH K ρ k (.move (.pass n (v, i))) (renamed K k c z)) φ =
      avg (textH K ρ k (.move (.pass n (v, Y))) z) fun r => φ (r.1, renamed K k c r.2) := by
  refine (avg_map ..).trans (Eq.trans ?_ ((avg_map ..).trans (avg_map ..)).symm)
  rw [step]
  split
  · exact kin_run ρ _ hN (kin_gate ρ _ _ _ n v Y i fun a ha l => (h a ha l).2) z.1.2.1 c _
  next q =>
  rw [gate_none (w := z.1.1) fun a ha l => q ⟨(a.party, a.dg, a.wait.bind (·.1)), (List.getElem?_map ..).trans (congrArg (Option.map _) ha), (h a ha l).1⟩, Moulin.Engine.lawU_pure,
    avg_pure, avg_pure]
theorem same_start (hk : Chain.Keyed G.R k) (hw : strOf (bareOf k.2) (widesOf k.2) = k.2) (i : Chain.Inv ρ G.R k u z.1.1 z.2.1)
    (hf : z.2.1.2 = false) (hs : u.source D gate t = some s) (j) (φ : Ends K k (Moulin.Engine.Seen G)) :
    avg (nameH K ρ k (.start j (t.at (second s)) s) (renamed K k c z)) φ =
      avg (textH K ρ k (.start j (t.at (second s)) s) z) fun r => φ (r.1, renamed K k c r.2) := by
  obtain ⟨low, b, hb⟩ := source_set i hf hs
  obtain ⟨a, ha⟩ : ∃ a, a = (k.first.1 none).getD b := ⟨_, rfl⟩
  have h0 : z.2.1.1 none = some a := by rw [i.first, ha, first_eq]; rfl
  have e : textH K ρ k (.start j (t.at (second s)) s) z =
      (Chain.moved K ρ (a.str b) (.start j (t.at (second s))) z.1).map fun r => (r.1, r.2, z.2) := by
    rcases s with _ | _
    · obtain rfl : a = b := Option.some.inj (h0.symm.trans hb)
      simp only [textH, Chain.host, keeper, h0, Option.elim_some, PMF.pure_bind]
    · simp only [spotOf] at hb
      simp only [textH, Chain.host, keeper, h0, hb, Option.elim_some, PMF.pure_bind]
  have same : Moulin.Engine.answer ρ (a.str b) (real (F := Keyed' F) ρ) (.start j (t.at (second s))) z.1.1 =
      Moulin.Engine.answer ρ ((naming D G).str k.2 (t.at (second s))) (real ρ) (.start j (t.at (second s))) z.1.1 := by
    by_cases st : z.1.1.Starts ρ j (t.at (second s))
    swap; · rw [Moulin.Engine.answer_start_not _ _ _ st, Moulin.Engine.answer_start_not _ _ _ st]
    obtain ⟨b', hb', set⟩ := (i.source hk hs (Chain.at_ok st.1)).2 hf low
    obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
    have e1 := str_bare (G := G) hw (a := a) (b := b) (by rw [ha, first_eq, Option.getD_some])
    rw [e1.1]
    refine reads G _ ρ ((naming D G).str k.2 (t.at (second s))) _ j _ _ fun x hx => ?_
    rw [Chain.at_old] at hx
    funext g y
    simp only [Block.str, Naming.str, naming]
    rw [(set x hx).2, (source_make hs).2.1 x hx, wide_eq]
    exact e1.2 ..
  rw [e, avg_map, Chain.moved, avg_map]
  refine (avg_map ..).trans (kin_run ρ _ hN (x := .start j (t.at (second s))) ?_ z.1.2.1 c _)
  have := kin_start (F := F) (k := k) ρ z.1.1 ((naming D G).str k.2 (t.at (second s))) j (t.at (second s))
  rw [← same] at this
  exact this
end MoulinUnaided.Whole.CrsLayer.Land
