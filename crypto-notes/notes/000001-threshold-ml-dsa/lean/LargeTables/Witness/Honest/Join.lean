import LargeTables.Witness.Honest.Game
import MoulinTables.Witness.Engine.Honest.Signs

/-! # Honest runs: the parts joined -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
open MoulinTables (Shares KeyTest)
open MoulinCores (Valid commitment)
open MoulinCores.Run.Honest (answered mem_aside mem_unif)
variable {p : Profile} {F : Frame p} {C' : Finset p.Party} {N : ℕ} {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {E : Ports F Q A Z β B}
  {h : (z : Q) → τ → PMF (A z × τ)} {H : Bytes → Out} {g : (z : Wire.Table F.rings) → z.Val} {k : (z : F.Table) → z.Val} {dealer : Bool} {key : KeyOnly.Key}
  {ν : Shares → PMF Pair}

theorem wire_full (z : Wire.Table F.rings) : g z ∈ z.law.support := by
  rcases z with (_ | _ | _) | (_ | _ | _ | _) | _ | _ <;> (rw [Wire.Table.law]; exact mem_unif _)
theorem table_full (z : F.Table) : k z ∈ z.law.support := by cases z <;> (rw [Table.law]; exact mem_unif _)
/-- An end under fixed functions beside the engine is a possible end beside random oracles. -/
theorem mem_runs {α : Type} {P : F.Player Z β B α} {u} (hk : key ∈ (ideal Stock.key).support) {r}
    (hr : r ∈ (lawWith (stepOn H g k C' N E h dealer key ν) P ({}, u)).support) :
    ((r.1, r.2.1), r.2.2) ∈ (lawWith h ((runs ∅ C' N E dealer ν P).via (answered (V' := fun _ => Out) H)) u).support := by
  have eq {α : Type} (m : F.Code Q A α) : ((m.via (answered g)).via (answered k)).via (answered (V' := fun _ => Out) H) = plainOn H g k m := by
    rw [via_via, via_via, plainOn]; congr 1; funext x
    rcases x with ((x | x) | x) | x <;> simp only [answered, via_call, via_pure]
  rw [runs, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨key, hk, ?_⟩
  rw [lawWith_via]
  refine mem_aside (g := k) table_full _ ?_
  rw [lawWith_via]
  refine mem_aside (g := g) wire_full _ ?_
  rw [← lawWith_via, ← lawWith_via, eq, plainOn, via_serve, lawWith_serve, PMF.mem_support_map_iff]
  refine ⟨r, ?_, rfl⟩
  convert hr using 3
  funext x s
  cases x <;> rfl
theorem Keyed.stored {x n t mem} {s : F.Home} (f : Fine key) (c : Keyed C' key (some x) n s t mem) : Stored s C' := by
  refine ⟨⟨x, fun j => (c.stage.1 j).1⟩, by rw [c.desk]; nofun, fun k hk => ⟨c.stage.2, fun j j' a b e e' => ?_, key.2, fun _ => {}, f.1, f.2.1, f.2.2, ?_, fun j _ _ _ => ?_⟩⟩
  · rw [(c.stage.1 j).1] at e; rw [(c.stage.1 j').1] at e'; cases e; cases e'; rfl
  · rw [c.desk] at hk; cases hk; rfl
  · rw [c.desk]
theorem exists_fine : ∃ key ∈ (ideal Stock.key).support, Fine key := MoulinTables.Run.Honest.exists_key
/-- Key generation behind any world. -/
theorem stores {X : F.Rules} {K : Clerk F Z β B} {allowed} (W : World X C' E K allowed) (part : PartKey) (S : Setup F X ∅ C') (a₀ : allowed 0) (a₁ : allowed 1)
    (ne : W.last 1 ≠ W.last 0) : ∃ aid u, (True, u) ∈ (lawWith W.h (closed ((fun r => Stored r.2 C') <$> runs ∅ C' N E false ν
      (do K.init.via (fun z => turned _ _ (.engine z)); keyOn K))) (W.first aid)).support := by
  obtain ⟨key, hk, f⟩ := exists_fine
  let g (z : Wire.Table F.rings) : z.Val := z.law.support_nonempty.some
  let k (z : F.Table) : z.Val := z.law.support_nonempty.some
  obtain ⟨x₀, x₁, mem, run⟩ := part p F X C' Q Z β A B E K allowed W N 0 g k ν key S a₀ a₁ ne f
  let aid : Fin 4 → W.Aid := ![x₀, x₁, W.some, W.some]
  obtain ⟨i, hi, st⟩ := W.init aid
  obtain ⟨r, hr, -, c, -⟩ := run aid i.2 rfl rfl st
  refine ⟨aid, r.2.2, mem_aside (g := 0) (fun _ => mem_unif _) _ ?_⟩
  rw [via_map, mem_lawWith_map]
  refine ⟨_, mem_runs (g := g) (k := k) hk (r := r) (mem_lawWith_seq.2 ⟨(i.1, {}, i.2), engine_lifts _ _ _ i hi, hr⟩), by simp only [eq_true (c.stored f)]⟩
theorem keyStores_of (runs : PartRuns) (part : PartKey) : KeyStores := fun p F X C' _ _ S z =>
  let ⟨W, ne, pos⟩ := runs p F X C' S z
  let ⟨aid, u, h⟩ := stores W part S (by decide) (by decide) ne
  pos aid _ u h
theorem keyStoresOnEngine_of (real : PartReal) (part : PartKey) : KeyStoresOnEngine := fun p F X C' _ _ fix S z m =>
  let ⟨W, ne, _, pos⟩ := real p F X C' fix S z m
  let ⟨aid, u, h⟩ := stores W part S trivial trivial (ne 1 (by decide))
  pos aid _ u h

/-! ## The dealer -/
/-- The store after the entries in l. -/
def dealt (y : Entry → p.Party → F.short.P) (l : List Entry) (t : F.setting.Store) : F.setting.Store := l.foldl (fun t e => Store.put t .short e (y e)) t
theorem put_other {G : Setting} (t : G.Store) {ρ} {a b : G.Stored ρ} (y) (x : b ≠ a ∨ t ρ a ≠ none) : t.put ρ a y ρ b = t ρ b := by
  simp only [Store.put]
  split_ifs with c
  · rw [update_self, update_of_ne (x.resolve_right (not_not.2 c.1))]
  · rfl
theorem put_here {G : Setting} (t : G.Store) {ρ} {a : G.Stored ρ} {y} (f : (G.kind ρ).Fits univ (G.f + #(G.storedAt ρ a) - 1) y) (x : t ρ a = none) :
    t.put ρ a y ρ a = some y := by simp only [Store.put, if_pos (And.intro x f), update_self]
theorem dealt_keeps {y : Entry → p.Party → F.short.P} {e v} (l : List Entry) {t : F.setting.Store} (ht : t .short e = some v) : dealt y l t .short e = some v := by
  induction l generalizing t with
  | nil => exact ht
  | cons a l ih => exact ih ((put_other (G := F.setting) t (ρ := .short) _ ((Classical.em (e = a)).symm.imp_right fun x => by subst x; rw [ht]; nofun)).trans ht)
theorem dealt_holds {y : Entry → p.Party → F.short.P} (fit : ∀ e, F.short.Fits univ (p.f + #(univ : Finset F.σ) - 1) (y e)) (l : List Entry) {t : F.setting.Store}
    (ht : ∀ e, t .short e = none ∨ t .short e = some (y e)) : ∀ e ∈ l, dealt y l t .short e = some (y e) := by
  induction l generalizing t with
  | nil => nofun
  | cons a l ih =>
    have here : Store.put t .short a (y a) .short a = some (y a) := (ht a).elim (put_here (G := F.setting) t (ρ := .short) (fit a)) fun x =>
      (put_other (G := F.setting) t (ρ := .short) _ (.inr (by rw [x]; nofun))).trans x
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact dealt_keeps l here
    · refine ih (fun b => ?_) e he
      by_cases x : b = a
      · subst x; exact .inr here
      · have o := put_other (G := F.setting) t (ρ := .short) (y a) (.inl x)
        exact (ht b).imp o.trans o.trans
theorem deals {X : F.Rules} {K : Clerk F Z β B} {allowed} (W : World X C' E K allowed) (S : Setup F X ∅ C') (f : Fine key) :
    ∃ t, ∀ aid u, W.St aid u 0 ∅ (fun _ _ => none) (fun _ _ _ _ => none) → ∃ r ∈ (lawWith (stepOn H g k C' N E W.h true key ν)
      (do let k : Option Public ← turned β B .key; turned β B (.share (fun _ => {}) 0); pure ((none : Option F.Dg), k.getD default, 0)) ({}, u)).support,
      r.1 = (none, key.pub, 0) ∧ Keyed C' key none 0 r.2.1 t (fun _ _ _ _ => none) ∧ W.St aid r.2.2 0 ∅ t fun _ _ _ _ => none := by
  let y (e : Entry) : p.Party → F.short.P := F.short.fill univ C' (fun _ => (Sum.elim key.2.1 key.2.2 e : ℤ)) 0
  have fit (e) : F.short.Fits univ (p.f + #(univ : Finset F.σ) - 1) (y e) := by
    obtain ⟨m, -, g, a, b, -⟩ := F.short.has_fill univ C' (fun _ => (Sum.elim key.2.1 key.2.2 e : ℤ)) 0 univ
    exact ⟨g, S.sets.2 ▸ a, b⟩
  refine ⟨dealt y (univ : Finset Entry).toList fun _ _ => none, fun aid u st => ?_⟩
  have loop (l : List Entry) : ∀ u t, W.St aid u 0 ∅ t (fun _ _ _ _ => none) → ∃ r ∈ (lawWith W.h
      (plainOn H g k (l.forM fun e => port (E.store e (y e)))) u).support, W.St aid r.2 0 ∅ (dealt y l t) fun _ _ _ _ => none := by
    induction l with
    | nil => exact fun u t s => ⟨((), u), mem_lawWith_pure.2 rfl, s⟩
    | cons e l ih =>
      intro u t s
      obtain ⟨a, ha, s⟩ := W.store aid u 0 ∅ t _ e (y e) s
      obtain ⟨b, hb, s⟩ := ih a.2 _ s
      refine ⟨b, ?_, s⟩
      rw [show (e :: l).forM _ = (port (E.store e (y e)) >>= fun _ => l.forM fun e => port (E.store e (y e)) : F.Code Q A Unit) from rfl, plain_bind, plain_port]
      exact mem_lawWith_seq.2 ⟨a, ha, hb⟩
  obtain ⟨b, hb, s⟩ := loop univ.toList u _ st
  let s₁ : F.Home := { desk := { book := { made := Set.univ, key := some key.pub } } }
  let s₂ : F.Home := { s₁ with stage := fun _ => .stored none, desk := { s₁.desk with mine := fun j => { key := Wire.keyPoints C' key.2 (fun _ => {}) j } } }
  refine ⟨((none, key.pub, 0), s₂, b.2), mem_lawWith_seq.2 ⟨(some key.pub, s₁, u), mem_turned.2 ?_, mem_lawWith_seq.2 ⟨((), s₂, b.2), mem_turned.2 ?_,
    mem_lawWith_pure.2 rfl⟩⟩, rfl, ⟨rfl, ⟨fun _ => ⟨rfl, rfl⟩, id⟩, fun e _ => dealt_holds fit _ (fun _ => .inl rfl) e (by simp)⟩, s⟩
  · simp only [turn, if_true, if_pos f.2.2, plain_pure]; exact mem_lawWith_pure.2 rfl
  · simp only [turn, if_true]
    rw [if_pos ⟨nofun, nofun⟩, plain_bind]
    exact mem_lawWith_seq.2 ⟨b, hb, mem_lawWith_pure.2 rfl⟩

/-- A path of the whole run on the real engine, at one point of all oracles. -/
theorem sign_path (real : PartReal) (part : PartKey) (sign : PartSign) {X : F.Rules} {S : Finset p.Party} {r : ℕ} (dealer : Bool) (msg : Bytes) {fix} (h : 1 < F.most)
    (J : Setup F X ∅ C') (z : F.Sized) (m : Mended X fix) (gives : Gives ν) (hS : #S = p.T) (hN : 1 ≤ N) (rk : p.rank = Moulin.ranked)
    (hr : MoulinTables.digitError r p.T₂ ≤ 40000) : ∃ (τ : Type) (w : (z : F.setting.Call) → τ → PMF (Call.Ans _ z × τ)) (u : τ) (H : _) (g : (z : Wire.Table F.rings) → z.Val)
      (k : (z : F.Table) → z.Val), ∃ key ∈ (ideal Stock.key).support, (Fine key ∧ ((∀ l, g (.pads l) = 0) ∧ ∀ v i j y, g (.mac v i j y) = 0) ∧ (∀ l i j y, k (.mac l i j y) = 0) ∧
        ∀ C, Twin C C' X.profile w u) ∧
      (∀ (m : Prog F.setting.Call (Call.Ans _) Prop) u', (True, u') ∈ (lawWith w m u).support → 0 < (Setting.real ∅ C' X.profile).Pr m) ∧
      ∃ z ∈ (lawWith (stepOn H g k C' N F.mailPorts w dealer key ν) (signWith (mailClerk X C' fix) dealer r S msg ⟨0, by omega⟩) ({}, u)).support, z.1.1 = key.pub ∧
        ∃ y ∈ z.1.2, Valid H key.pub.pk msg y ∧ msg ∈ z.2.1.desk.book.signed ∧ z.2.1.desk.book.key = some key.pub ∧ ¬ z.2.1.split ∧
          ∀ j, z.2.1.salts j = (if dealer then 0 else 2) + 2 ∧ ∃ kid, z.2.1.stage j = .stored kid := by
  obtain ⟨W, ne, ⟨zero, twin⟩, pos⟩ := real p F X C' fix J z m
  obtain ⟨key, hk, f⟩ := exists_fine
  let H : Bytes → Out := fun _ => MoulinTables.Witness.answer
  obtain ⟨g, flat, sign⟩ := sign p F X C' S _ _ _ _ _ F.mailPorts _ W N r H key msg h ν J gives hS hN rk hr f MoulinTables.Witness.answer_admitted.2 zero
  let k : (z : F.Table) → z.Val := fun | .weights _ => 0 | .mac .. => 0
  obtain ⟨a₀, a₁, kid, n, D, t, mem, hn, hD, hkid, keyed⟩ : ∃ a₀ a₁ kid n D t mem, n = (if dealer then 0 else 2) ∧ (2 ∉ D ∧ 3 ∉ D) ∧ (∀ x ∈ kid, ∀ i, 2 ≤ i → W.last i ≠ x) ∧
      ∀ aid u, aid 0 = a₀ → aid 1 = a₁ → W.St aid u 0 ∅ (fun _ _ => none) (fun _ _ _ _ => none) →
      ∃ x ∈ (lawWith (stepOn H g k C' N F.mailPorts W.h dealer key ν) (if dealer then (do
          let k : Option Public ← turned _ _ .key; turned _ _ (.share (fun _ => {}) 0); pure (none, k.getD default, 0))
        else (fun x => (some x.1, x.2, 2)) <$> keyOn (mailClerk X C' fix)) ({}, u)).support,
        x.1 = (kid, key.pub, n) ∧ Keyed C' key kid n x.2.1 t mem ∧ W.St aid x.2.2 n D t mem := by
    cases dealer
    · obtain ⟨a₀, a₁, mem, run⟩ := part p F X C' _ _ _ _ _ F.mailPorts _ _ W N H g k ν key J trivial trivial (ne 1 (by decide)) f
      refine ⟨a₀, a₁, some (W.last 0), 2, {0, 1}, fun _ _ => none, mem, rfl, by decide, fun x hx i hi => ?_, fun aid u e₀ e₁ st => ?_⟩
      · cases hx; exact ne i (by rintro rfl; exact absurd hi (by decide))
      · obtain ⟨x, hx, e, c, st⟩ := run aid u e₀ e₁ st
        exact ⟨((some x.1.1, x.1.2, 2), x.2), mem_lawWith_map.2 ⟨x, hx, rfl⟩, by rw [e], c, st⟩
    · obtain ⟨t, run⟩ := deals (H := H) (g := g) (k := k) (N := N) (ν := ν) W J f
      exact ⟨W.some, W.some, none, 0, ∅, t, fun _ _ _ _ => none, rfl, by decide, nofun, fun aid u _ _ st => run aid u st⟩
  obtain ⟨a₂, a₃, sign⟩ := sign k dealer kid n D t mem hD hkid (by
    obtain ⟨i, -, st⟩ := W.init ![a₀, a₁, W.some, W.some]
    obtain ⟨x, -, -, c, -⟩ := keyed _ i.2 rfl rfl st
    exact ⟨_, c⟩)
  let aid : Fin 4 → W.Aid := ![a₀, a₁, a₂, a₃]
  obtain ⟨i, hi, st⟩ := W.init aid
  obtain ⟨x, hx, e, c, st⟩ := keyed aid i.2 rfl rfl st
  obtain ⟨z, hz, y, hy, valid, signed, stored, one⟩ := sign aid x.2.1 x.2.2 rfl rfl c st
  refine ⟨W.τ, W.h, W.first aid, H, g, k, key, hk, ⟨f, flat, fun _ _ _ _ => rfl, fun C => twin C aid⟩, pos aid, ((key.pub, z.1), z.2), mem_lawWith_seq.2 ⟨(i.1, {}, i.2), engine_lifts _ _ _ i hi, ?_⟩,
    rfl, y, hy, valid, signed, stored, one.1, fun j => ⟨hn ▸ (one.2 j).1, _, (one.2 j).2⟩⟩
  let rest (y : Option F.Dg × Public × ℕ) : F.Player F.Mail F.setting.Sent (fun z => Call.Ans _ z.call) (Public × Option Sig) := (y.2.1, ·) <$> (do
    let (a, _) ← batchOn (mailClerk X C' fix) (.attempts y.1 2) (y.2.2 + 1); let (a', _) ← batchOn (mailClerk X C' fix) (.kits y.1 2) (y.2.2 + 2)
    (closing F.rings r S y.2.1 msg (F.name a ⟨0, by omega⟩) (F.name a' ⟨0, by omega⟩)).via (movedOn _ _))
  have both := mem_lawWith_seq.2 ⟨x, hx, show ((key.pub, z.1), z.2) ∈ (lawWith _ (rest x.1) x.2).support by rw [e]; exact mem_lawWith_map.2 ⟨z, hz, rfl⟩⟩
  cases dealer
  · exact both
  · simpa only [if_true, bind_assoc, pure_bind] using both
theorem signsOnEngine_of (real : PartReal) (part : PartKey) (sign : PartSign) : SignsOnEngine := by
  intro p F X C' S N r dealer msg fix h ν J z m gives hS hN rk hr
  obtain ⟨τ, w, u, H, g, k, key, hk, -, pos, z, hz, -, y, hy, valid, signed, stored, one, -⟩ := sign_path (N := N) real part sign dealer msg h J z m gives hS hN rk hr
  refine pos _ z.2.2 (mem_aside (g := H) (fun _ => mem_unif _) _ ?_)
  rw [signing, via_bind, mem_lawWith_seq]
  refine ⟨_, mem_runs (g := g) (k := k) hk (r := (z.1.2, z.2)) (mem_lawWith_map.2 ⟨z, hz, rfl⟩), ?_⟩
  simp only [Valid, accepts, verify_fixed, pure_bind] at valid
  simp only [Option.mem_def.1 hy, stored, via_bind, via_accepts', via_call, answered, accepts, verify_fixed, pure_bind, via_pure]
  exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj valid), signed, one⟩).symm)

end LargeTables.Witness.Honest
