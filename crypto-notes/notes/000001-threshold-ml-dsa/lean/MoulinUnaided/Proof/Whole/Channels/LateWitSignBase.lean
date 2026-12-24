import MoulinUnaided.Proof.Whole.Channels.LateWitCom
import MoulinUnaided.Proof.Whole.Channels.LateWitKeyed
open Common
noncomputable section
open Classical Finset
namespace MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter MoulinUnaided.Whole.LatticeCommit
open Common (ofCoins Two)
section
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α : Type} {K : Moulin.Engine.After F α} {O : (z : K.Z) → K.V z} {ρ : Moulin.Engine.Rules G} {s : Moulin.Engine.Crs G} {w : Moulin.Engine.World G} {z : K.σ}
theorem starts_at {t : Moulin.Engine.Task G} {j r} (ht : t.Ok) (hj : j ∈ (t.old ∪ t.new) \ G.C) (hc : w.runs.length < ρ.nb)
    (hR : (Moulin.Engine.honest t.old).head? = some j → j ∈ t.old ∧ (t.to.isSome → w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R))
    (h : Enter.Hops (crew (Moulin.Engine.scene ρ s t) j) r) (hr : r ≠ .inl none) :
    ∃ x, let a : Moulin.Engine.Run G := ⟨j, (t, []), x, 0, none, 0, none, none⟩
      Moves K O ρ s (.start j t) w z (sight a r) { w with runs := w.runs ++ [landed a r], tags := tagged a r ++ w.tags } z := by
  obtain ⟨x, hx, hp⟩ : ∃ x, Enter.Hops (Moulin.Engine.drawn j) (.inl x) ∧ Enter.Hops (if (Moulin.Engine.honest t.old).head? = some j then (Moulin.Engine.scene ρ s t).party j x
      else if j ∈ t.old then (Moulin.Engine.scene ρ s t).party j x else Moulin.Engine.newcomer j (t.to.getD 0)).run r := by
    by_cases ho : j ∈ t.old
    · rw [crew, if_pos (show j ∈ (Moulin.Engine.scene ρ s t).t.old from ho), Moulin.Engine.liftM_eq, Moulin.Engine.run_lift_bind] at h
      obtain ⟨x, hx, h⟩ := h.quiet_bind (Moulin.Engine.Quiet.drawn j)
      exact ⟨x, hx, by rwa [if_pos ho, ite_self]⟩
    · obtain ⟨x, hx⟩ := exists_hops (Moulin.Engine.Quiet.drawn j)
      rw [crew, if_neg (show j ∉ (Moulin.Engine.scene ρ s t).t.old from ho)] at h
      exact ⟨x, hx, by rwa [if_neg ho, if_neg fun h => ho (hR h).1]⟩
  refine ⟨x, ?_⟩
  have hm := settles (K := K) (O := O) (ρ := ρ) (s := s) (z := z) (c := w.runs.length)
    (w := { w with runs := w.runs ++ [⟨j, (t, []), x, 0, none, 0, none, none⟩] }) (a := ⟨j, (t, []), x, 0, none, 0, none, none⟩) hp hr
  unfold Moves
  rw [Moulin.Engine.answer, if_pos ⟨ht, hj, hc, fun h => (hR h.1).2 h.2⟩]
  refine Under.cbind (a := .inl x) ?_ (by simpa [Moulin.Engine.real] using hm)
  rw [show (Moulin.Engine.real (F := F) ρ s).exact w.runs.length = false from rfl, Bool.and_false]
  exact hops hx
theorem gates_at {c a e v y z'} (ha : w.runs[c]? = some a) (hl : a.Leads) (hk : a.kept.isSome) (hp : c ∉ w.passed)
    (hT : w.Tagged .final a.dg) (he : w.entry ρ s a = some e) (hz : Walk O (K.enter v e z) (some y, z')) :
    Moves K O ρ s (.pass c v) w z (some y) { w with passed := c :: w.passed } z' := by
  unfold Moves
  simp only [Moulin.Engine.answer, ha]
  rw [if_pos ⟨hl, hk, hp, hT⟩]
  refine Under.cmap (a := some y) (fun r : Option F.T => (r, if r.isSome then { w with passed := c :: w.passed } else w)) ?_
  show Under O K.around (ofCoins ((w.entry ρ s a).elim (pure none) fun e => Coin.call (Moulin.Engine.Top.enter v e))) z _ _
  rw [he]
  exact Under.call hz
end
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α : Type} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {W : Keyed F α} {ρ : Moulin.Engine.Rules G}
  {OK : (z : W.K.Z) → W.K.V z} {OG : Moulin.Engine.Point G → Moulin.Engine.Val G} {s : Moulin.Engine.Crs G} {K : ComKeys G} {u u' : Notes G} {w w' : Moulin.Engine.World G} {z : W.K.σ}
def Opens (u : Notes G) (c : ℕ) (j : Moulin.Engine.Party G) (d : Moulin.Engine.Digest G) (e : Option Moulin.Engine.Echo) (y : Moulin.Engine.Piece × Bits) (l : List ℕ) (u' : Notes G) :
    Prop := ((∀ n ∈ e, j ∉ n.pieces d.1) ∧ l = [] ∧ u' = u) ∨ ∃ n ∈ e, j ∈ n.pieces d.1 ∧ u.opened.lookup (j, n, d.under n) = none ∧
    (u.kept.lookup (c, number n) = none ∨ u.kept.lookup (c, number n) = some y) ∧ l = opening y ∧
    u' = { u with kept := u.kept.filter (·.1 ≠ (c, number n)), sent := ((j, n, d.under n), opening y) :: u.sent }
theorem under_task (d : Moulin.Engine.Digest G) (e : Moulin.Engine.Echo) : (d.under e).1 = d.1 := by
  unfold Moulin.Engine.Digest.under Moulin.Engine.Digest.near; split
  · split <;> rfl
  · rfl
theorem tell_shows {c j d e y l} (hs : (seenOf w)[c]? = some (j, d, e)) (h : Opens u c j d e y l u') :
    Tells W ρ s OK OG (opens c u) (w, z) (l, u') (w, z) := by
  refine tell_look.bind ?_
  rcases h with ⟨h, rfl, rfl⟩ | ⟨n, rfl, h1, h3, h4, rfl, rfl⟩
  · rcases e with _ | n
    · simp only [hs]; exact .pure _
    · simp only [hs]
      rw [if_pos (.inl (by rw [under_task]; exact h n rfl))]
      exact .pure _
  · simp only [hs, under_task, h1, h3, not_true, Option.isSome_none, Bool.false_eq_true, or_self, if_false]
    refine Under.bind (a := y) (s' := (w, z)) (by
      rcases h4 with h4 | h4 <;> rw [h4]
      exacts [Under.sample (PMF.mem_support_uniformOfFintype y), .pure y]) (Under.map (a := ()) _ ?_)
    split
    exacts [.pure _, Under.call (.pure _)]
def fixed (w : Moulin.Engine.World G) (j : Moulin.Engine.Party G) (d : Moulin.Engine.Digest G) (e : Option Moulin.Engine.Echo) (v : Moulin.Engine.Val G) : Moulin.Engine.World G :=
  e.elim w fun n => if n = .four ∨ j ∈ d.1.old then w.fix n d v else w
theorem acts_reply_at {c j d e r held off y d' e' l v p} (hs : (seenOf w)[c]? = some (j, d, e))
    (h2 : d.2 = [] → u.made.lookup c = some (r.aux j)) (h5 : ∀ n ∈ e, u.Passes K j n d r)
    (hv : ∀ n ∈ e, n = .four ∨ j ∈ d.1.old → OG (name d.near, n, ∑ i ∈ n.pieces d.1, piece (r.aux i)) = v)
    (h : Moves (W.on (pure 0)) OK ρ s (.reply c r held off) (fixed w j d e v) z y w' z)
    (hs' : (seenOf w')[c]? = some (j, d', e')) (hu : Opens u c j d' e' p l u') :
    Acts name W ρ OK OG s K (.move (.reply c r held off)) u w z (y, l) u' w' z := by
  refine acts ?_
  simp only [layer]
  refine tell_look.bind ?_
  simp only [hs]
  rw [if_neg fun h => h.2 (h2 h.1)]
  rcases e with _ | n
  · exact (tell h).bind ((tell_shows hs' hu).map _)
  · dsimp only
    rw [if_pos (h5 n rfl)]
    by_cases k : n = .four ∨ j ∈ d.1.old
    · rw [if_pos k]
      rw [fixed, Option.elim_some, if_pos k, ← hv n rfl k] at h
      exact (Under.call ((Walk.call (O := low OK OG) (.inl _)).map _)).bind ((Under.call (.pure _)).bind
        ((tell h).bind ((tell_shows hs' hu).map _)))
    · rw [if_neg k]
      rw [fixed, Option.elim_some, if_neg k] at h
      exact (tell h).bind ((tell_shows hs' hu).map _)
end MoulinUnaided.Engine.Witness.Walk

namespace MoulinUnaided.Whole.Pairwise.Path
open MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins Two)
open Common (Game Nothing)
variable {G : Moulin.Engine.Setup} {T : Kinds} {I Q₀ α : Type} {R₀ : Q₀ → Type} {B : Net G T I R₀} {N : Hosts G} {Λ : Game I R₀ α}
  {O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y} {S : Sight B Λ.σ} {K : Kem} {nb : ℕ} {f : Prf G T} {k : Drawn N}
  {a : Aim G T} {x : B.Q} {e : Given G} {u : Notes N T} {rid : T.Sid} {m m' : B.μ} {z z' : Λ.σ} {v : Vault G T} {r : B.R x}
  {done : Done T} (hb : Below O B x a m z r done m' z') (h1 : a.run < nb) (h2 : a.run ∉ u.out)
include hb h1 h2
theorem starts_at {sl : Moulin.Engine.Party G → Slot N} (hC : Disjoint (a.task.old ∪ a.task.new) G.C) (hs : a.step = .start) (hd : done = .started)
    (hr : ∀ no ∈ B.record a.task, a.seat ∈ a.task.old → (u.rings (.inr no, a.seat)).isSome)
    (h : ∀ i, Keyed a.task a.seat i → K.key (k.pk (N.host i)) ∧ u.slot a.seat i = some (sl i)) :
    ∃ y u', Run O S K f k (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) (.go x e) u) (m, z, v) (some (r, y), u') (m', z', v) ∧
      u'.rings = u.rings ∧ u'.rid = u.rid ∧ u'.out = u.out ∧ (∀ c', c' ≠ a.run → u'.own c' = u.own c') ∧
      (∀ j' i, j' ≠ a.seat → u'.used j' i = u.used j' i) ∧
      ∀ i, u'.own a.run i = if Keyed a.task a.seat i then some (.inl (sl i)) else none := by
  have nc (i) (hi : Keyed a.task a.seat i) : i ∉ G.C := disjoint_left.1 hC hi.2.1
  let own (i : Moulin.Engine.Party G) : Option (Slot N ⊕ Bytes × Block) := if ¬ Keyed a.task a.seat i then none else
    if i ∈ G.C then some (.inr (K.enc (e.pk i) (e.seed i))) else (u.slot a.seat i).map .inl
  refine ⟨{ ct := fun i => (own i).elim [] (·.elim (k.table · |>.1) (·.1)) }, { u with
    own := Function.update u.own a.run own
    used := fun j' i => u.used j' i + if j' = a.seat ∧ Keyed a.task a.seat i then 1 else 0 }, run_layer hb h1 h2 ?_, rfl, rfl, rfl,
    fun c' ne => Function.update_of_ne ne _ _, fun j i ne => by simp [ne], fun i => ?_⟩
  · simp only [moves, hs]
    rw [if_pos ⟨fun i hi => (if_neg (nc i hi)).mpr ⟨(h i hi).1, by rw [(h i hi).2]; rfl⟩, hr⟩]
    refine (run_go hb).bind ?_
    simp only [adds, hd]
    exact .pure _
  · by_cases hi : Keyed a.task a.seat i
    · simp [own, hi, nc i hi, (h i hi).2]
    · simp [own, hi]
theorem firsts_at {label} {κ : Moulin.Engine.Party G → Block} (hs : a.step = .first rid label) (hd : ∃ n d y, done = .echo n d y)
    (hr : u.rings (.inl rid, a.seat) = none) (ho : ∀ i ∈ (a.task.old ∪ a.task.new).erase a.seat,
      (∃ s, u.own a.run i = some (.inl s) ∧ κ i = paired K f k s label (e.ct i)) ∨ u.own a.run i = none ∧
        ∃ no ∈ B.record a.task, u.key (.inr no) a.seat i < v.keys.length ∧ v.key (u.key (.inr no) a.seat i) = .inl (κ i))
    (hc : ∀ i, Keyed a.task a.seat i → K.ct (e.ct i)) :
    ∃ y u' v', Run O S K f k (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) (.go x e) u) (m, z, v) (some (r, y), u') (m', z', v') ∧
      v'.lost = v.lost ∧ v.keys <+: v'.keys ∧ Holds u' v' rid a.seat (· ∈ (a.task.old ∪ a.task.new).erase a.seat) κ ∧
      u'.rid = Function.update u.rid a.run rid ∧ u'.out = u.out ∧ u'.own = u.own ∧
      ∀ w, w ≠ (.inl rid, a.seat) → u'.rings w = u.rings w := by
  have grow {s s' : St B Λ} (l : Grown s s') {b κ} (h : b < s.2.2.keys.length ∧ s.2.2.key b = .inl κ) :
      b < s'.2.2.keys.length ∧ s'.2.2.key b = .inl κ := by
    obtain ⟨t, e⟩ := l.1
    refine ⟨h.1.trans_le l.1.length_le, Eq.trans ?_ h.2⟩
    simp only [Vault.key, ← e, List.getD_append _ _ _ _ h.1]
  obtain ⟨ring, s₁, r₁, l₁, q₁⟩ := run_family (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m', z', v)) (Rel := Grown)
    (fun _ => ⟨List.prefix_rfl, rfl, rfl, rfl⟩)
    (fun _ _ _ a b => ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩)
    (P := fun i b s => i ∈ (a.task.old ∪ a.task.new).erase a.seat → b < s.2.2.keys.length ∧ s.2.2.key b = .inl (κ i))
    (p := fun i => match u.own a.run i with
      | some (.inl s) => svc (.pair s label (e.ct i))
      | some (.inr own) => if h : i ∈ G.C then svc (.pairC a.seat ⟨i, h⟩ own label (e.ct i)) else pure 0
      | none => pure ((B.record a.task).elim 0 fun no => u.key (.inr no) a.seat i))
    (fun i b s s' h l hi => grow l (h hi))
    fun i s hs => by
      split
      · next y hy =>
        refine ⟨_, _, run_pair y label _, ⟨List.prefix_append _ _, rfl, rfl, rfl⟩, fun hi => ⟨by simp, ?_⟩⟩
        obtain ⟨s₀, e1, e2⟩ | ⟨e1, -⟩ := ho i hi <;> cases hy.symm.trans e1
        simp [Vault.key, e2]
      · next y hy =>
        split
        · next hi => exact ⟨_, (s.1, s.2.1, _), Under.call (.ret _), ⟨List.prefix_append _ _, rfl, rfl, rfl⟩,
            fun h => by obtain ⟨s₀, e1, e2⟩ | ⟨e1, -⟩ := ho i h <;> cases hy.symm.trans e1⟩
        · exact ⟨_, _, .pure _, ⟨List.prefix_rfl, rfl, rfl, rfl⟩,
            fun h => by obtain ⟨s₀, e1, e2⟩ | ⟨e1, -⟩ := ho i h <;> cases hy.symm.trans e1⟩
      · next hy =>
        refine ⟨_, _, .pure _, ⟨List.prefix_rfl, rfl, rfl, rfl⟩, fun h => ?_⟩
        obtain ⟨s₀, e1, e2⟩ | ⟨-, no, e1, e2⟩ := ho i h
        · cases hy.symm.trans e1
        · rw [Option.mem_def.1 e1]; exact grow hs e2
  let u₁ : Notes N T := { u.keep (.inl rid) (Function.update (fun _ => none) a.seat ring) with
    rid := Function.update u.rid a.run rid }
  have key (i) : u₁.key (.inl rid) a.seat i = ring i := by simp [u₁, Notes.key, Notes.keep, hr]
  have held : Holds u₁ s₁.2.2 rid a.seat (· ∈ (a.task.old ∪ a.task.new).erase a.seat) κ := fun i hi => key i ▸ q₁ i hi
  obtain ⟨y, ⟨m₂, z₂, v'⟩, r₂, l₂, -⟩ := run_adds (O := O) (S := S) (K := K) (f := f) (k := k) (x := x) (e := e) (r := r)
    (u := u₁) (Function.update_self ..) (.inr hd) held
  obtain rfl : m₂ = m' := l₂.2.2.1.trans l₁.2.2.1
  obtain rfl : z₂ = z' := l₂.2.2.2.trans l₁.2.2.2
  refine ⟨y, u₁, v', run_layer hb h1 h2 ?_, l₂.2.1.trans l₁.2.1, l₂.1 ▸ l₁.1,
    fun i hi => ⟨l₂.1 ▸ (held i hi).1, (l₂.key _).trans (held i hi).2⟩, rfl, rfl, rfl, fun w hw => ?_⟩
  · simp only [moves, hs]
    rw [if_neg (not_not.2 hc)]
    refine (run_go hb).bind ?_
    dsimp only
    rw [if_neg (by obtain ⟨_, _, _, rfl⟩ := hd; simp)]
    exact r₁.bind r₂
  · obtain ⟨w, b⟩ := w
    by_cases e : w = .inl rid
    · subst e
      have : b ≠ a.seat := fun e => hw (e ▸ rfl)
      simp [u₁, Notes.keep, Function.update_of_ne this]
    · simp [u₁, Notes.keep, e]
def given (S : Sight B Λ.σ) (f : Prf G T) (κ : Moulin.Engine.Party G → Moulin.Engine.Party G → Block) (rid : T.Sid) (z : Λ.σ) (a : Aim G T) : Given G :=
  match a.step with
  | .test n d y => ⟨fun _ => [], fun _ => [], 0, fun i => f (κ i a.seat) (.echo ⟨n, i, a.seat, d, y i⟩),
      fun i => S.sealed z d i a.seat + f (κ i a.seat) (.encryption rid i a.seat)⟩
  | _ => ⟨fun _ => [], fun _ => [], 0, 0, 0⟩
omit hb h1 h2 in
def Ends (S : Sight B Λ.σ) (f : Prf G T) (κ : Moulin.Engine.Party G → Moulin.Engine.Party G → Block) (x : B.Q) (t : Moulin.Engine.Task G) (done : Done T) (y : B.R x × Λ.σ) (u : Notes N T) (y' : B.R x × Λ.σ)
    (u' : Notes N T) : Prop := match done with
  | .gated _ => ∃ π, y' = S.refit x t none π y
  | .wave n d => u' = u ∧ ∃ π, y' = S.refit x t (some n) π y ∧ ∀ a ∈ t.old, ∀ b ∈ t.old, a < b → π a b = f (κ a b) (.request n d)
  | _ => y' = y ∧ u' = u
omit hb h1 h2 in
theorem Ends.plain {κ t y y' u'} (h : Ends S f κ x t done y u y' u') (hd : done = .nothing ∨ ∃ n d l, done = .echo n d l) : y' = y ∧ u' = u := by
  rcases hd with rfl | ⟨_, _, _, rfl⟩ <;> exact h
theorem goes_at {κ : Moulin.Engine.Party G → Moulin.Engine.Party G → Block} (hC : Disjoint (a.task.old ∪ a.task.new) G.C) (hr : u.rid a.run = some rid)
    (sym : ∀ b ∈ a.task.old ∪ a.task.new, ∀ c ∈ a.task.old ∪ a.task.new, b ≠ c → κ b c = κ c b)
    (h : ∀ b ∈ a.task.old ∪ a.task.new, Holds u v rid b (· ∈ (a.task.old ∪ a.task.new).erase b) (κ b)) (hj : a.seat ∈ a.task.old ∪ a.task.new)
    (hs : a.step = .other ∨ ∃ n d y, a.step = .test n d y ∧ ∀ i ∈ (senders a.task n).erase a.seat, S.logged (m, z) i n d (y i))
    (hd : done ≠ .started) : ∃ r' y u' z'' v', Run O S K f k (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) (.go x (given S f κ rid z a)) u)
      (m, z, v) (some (r', y), u') (m', z'', v') ∧ v'.keys = v.keys ∧ v'.lost = v.lost ∧ u'.rid = u.rid ∧ u'.out = u.out ∧
      (∀ w j, u'.rings (.inl w, j) = u.rings (.inl w, j)) ∧
      Ends S f κ x a.task done (r, z') u (r', z'') u' := by
  obtain ⟨o, ⟨m₁, z₁, v'⟩, p, r', y, u', rfl, rfl, q⟩ := tested (f := f) (K := K) (k := k) (e := given S f κ rid z a) hb h1 h2 hC hr sym h hj
    (hs.imp id fun ⟨n, d, y, e, q⟩ => ⟨n, d, y, e, fun i hi => ⟨by simp only [given, e], q i hi⟩, fun _ i _ => by simp only [given, e]⟩)
    (P := fun o t => ∃ r' y u', o = (some (r', y), u') ∧ t.1 = m' ∧ t.2.2.keys = v.keys ∧ t.2.2.lost = v.lost ∧ u'.rid = u.rid ∧
      u'.out = u.out ∧ (∀ w j, u'.rings (.inl w, j) = u.rings (.inl w, j)) ∧
      Ends S f κ x a.task done (r, z') u (r', t.2.1) u') fun v₁ l => by
    have plain (hd : done = .nothing ∨ ∃ n d y, done = .echo n d y) := run_adds (O := O) (S := S) (K := K) (f := f) (k := k)
      (s := (m', z', v₁)) (x := x) (e := given S f κ rid z a) (r := r) hr hd
      fun i hi => ⟨l.1 ▸ (h _ hj i hi).1, (l.key _).trans (h _ hj i hi).2⟩
    clear hb
    cases done with
    | started => exact absurd rfl hd
    | nothing =>
      obtain ⟨y, t, p, l', -⟩ := plain (.inl rfl)
      exact ⟨_, t, p, r, y, u, rfl, l'.2.2.1, l'.1.trans l.1, l'.2.1.trans l.2.1, rfl, rfl, fun _ _ => rfl,
        congrArg _ l'.2.2.2, rfl⟩
    | echo n d y =>
      obtain ⟨y, t, p, l', -⟩ := plain (.inr ⟨_, _, _, rfl⟩)
      exact ⟨_, t, p, r, y, u, rfl, l'.2.2.1, l'.1.trans l.1, l'.2.1.trans l.2.1, rfl, rfl, fun _ _ => rfl,
        congrArg _ l'.2.2.2, rfl⟩
    | gated no =>
      simp only [adds, hr]
      obtain ⟨π, ⟨m₁, z₁, v₂⟩, r₁, l'⟩ := run_pairs (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m', z', v₁)) (P := a.task.old)
        (d := Classical.arbitrary _) (p := fun c b => do
          let u := u.keep (.inr no) fun i => if i ∈ a.task.new then u.rings (.inl rid, i) else none
          pure (← svc (.eval (u.key (.inl rid) c b) (.pad rid)), ← svc (.eval (u.key (.inl rid) c b) (.share rid))))
        fun c b s₁ _ _ _ _ => by
        obtain ⟨_, s₂, r, l, -⟩ := run_eval (O := O) (S := S) (K := K) (f := f) (k := k) _ (.pad rid) s₁
        obtain ⟨_, s₃, r', l', -⟩ := run_eval (O := O) (S := S) (K := K) (f := f) (k := k) _ (.share rid) s₂
        exact ⟨_, s₃, r.bind (r'.bind (.pure _)), .trans _ _ _ l l'⟩
      obtain ⟨l₀, l₁, rfl, rfl⟩ := l'
      exact ⟨_, _, r₁.bind (Run.map _ (Under.call (.ret _))), _, _, _, rfl, rfl, l₀.trans l.1, l₁.trans l.2.1, rfl, rfl,
        fun w j => by simp [Notes.keep], π, rfl⟩
    | wave n d =>
      simp only [adds, hr]
      obtain ⟨π, ⟨m₁, z₁, v₂⟩, r₁, l', val⟩ := run_even (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m', z', v₁))
        (P := fun c π => ∀ b, c ∈ a.task.old → b ∈ a.task.old → c < b → π b = f (κ c b) (.request n d))
        (p := fun c => Moulin.Engine.family fun b => if c < b ∧ c ∈ a.task.old \ G.C ∧ b ∈ a.task.old \ G.C then
          svc (.eval (u.key (.inl rid) c b) (.request n d)) else pure (Classical.arbitrary _)) fun c s₁ h₁ => by
        refine run_even (P := fun b x => c ∈ a.task.old → b ∈ a.task.old → c < b → x = f (κ c b) (.request n d)) fun b s₂ h₂ => ?_
        split
        · obtain ⟨_, s₃, r, l₃, q⟩ := run_eval (O := O) (S := S) (K := K) (f := f) (k := k) (u.key (.inl rid) c b) (.request n d) s₂
          exact ⟨_, s₃, r, l₃, fun hc hb lt => q _ ((h₂.key _).trans ((h₁.key _).trans ((l.key _).trans
            (h c (mem_union_left _ hc) b (mem_erase.2 ⟨lt.ne', mem_union_left _ hb⟩)).2)))⟩
        · next no => exact ⟨_, _, .pure _, .refl _, fun hc hb lt => absurd ⟨lt, mem_sdiff.2 ⟨hc, disjoint_left.1 hC (mem_union_left _ hc)⟩,
            mem_sdiff.2 ⟨hb, disjoint_left.1 hC (mem_union_left _ hb)⟩⟩ no⟩
      obtain ⟨l₀, l₁, rfl, rfl⟩ := l'
      exact ⟨_, _, r₁.bind (Run.map _ (Under.call (.ret _))), _, _, _, rfl, rfl, l₀.trans l.1, l₁.trans l.2.1, rfl, rfl,
        fun _ _ => rfl, rfl, π, rfl, fun c hc b hb => val c b hc hb⟩
  exact ⟨r', y, u', z₁, v', p, q⟩
end MoulinUnaided.Whole.Pairwise.Path
