import Refine.Freshet.Proof.Links.Turn
/-! # What the vault and the list of inputs hold -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Whole.Frame Hid

/-- Two inputs have one digest, or one has a digest of zeros. -/
def Faulty (O : Oracles) (L : List Input) : Prop := (∃ e ∈ L, ∃ e' ∈ L, e ≠ e' ∧ dig O e = dig O e') ∨ ∃ e ∈ L, dig O e = zeros 64
omit [Lock] in
theorem Faulty.mono {O L L'} (h : Faulty O L) (s : L ⊆ L') : Faulty O L' :=
  h.imp (fun ⟨e, a, e', b, c⟩ => ⟨e, s a, e', s b, c⟩) fun ⟨e, a, c⟩ => ⟨e, s a, c⟩
omit [Lock] in
theorem same_of {O L} (h : ¬ Faulty O L) {s s' x x'} (a : (s, x) ∈ L) (b : (s', x') ∈ L) (e : bytesG O s x 64 = bytesG O s' x' 64) : (s, x) = (s', x') :=
  not_not.1 fun c => h (.inl ⟨_, a, _, b, c, e⟩)
def rank : Local → ℕ
  | .idle | .greeted _ => 0 | .joined _ => 1 | .dealt _ => 2 | .checked _ => 3 | .echoed _ => 4 | _ => 5
def Plans (n : Notes Y) (d : Bytes) : Prop := ∃ x, ("freshet/plan", x) ∈ n.hashed ∧ d = bytesG Y.O "freshet/plan" x 64
def Keyed (v : Vault Y) (once : Bytes) (k : Bytes × Bytes) : Prop := oneTime Y.O once = .ok k ∧ v.onces.find? (·.1 = k.1) = some k
def Loc (g : Group) (v : Vault Y) (lv : Bytes) (N : Party Y → Notes Y) (l : Party Y) : Local → Prop
  | .joined z => z.lives = lv ∧ z.keys = (N l).keys g l ∧ ∃ k, Keyed v z.once k
  | .dealt z => z.keys = (N l).keys g l ∧ ∀ j ∉ Y.C, z.verdicts[j.val]! ≠ 2 ∧
      (z.lives[j.val]! = zeros 64 ∨ (N j).seeds ≠ [] ∧ z.lives[j.val]! = cut lv (64 * j.val) 64)
  | .opened x => Plans (N l) x.digest
  | .voter τ _ => Plans (N l) (τ.bytes.take 64)
  | _ => True
def sealedText (O : Oracles) (g : Group) (sid : Bytes) (i : ℕ) (front : Bytes) : Bytes :=
  Nilas.formatted (label "freshet/deal") (headerDig O sid i (front.take g.headerLen))
/-- The front that dealer j sent to m. -/
def Front (g : Group) (N : Party Y → Notes Y) (j m : Party Y) (e : Link Y) : Prop :=
  (∀ i, ∃ e' ∈ (N j).links i, e'.front = e.front) ∧ frontStrings g e.sid (j + 1) e.front ⊆ (N j).hashed ∧
    e.front.take 64 = digestsDig Y.O (e.front.drop (g.headerLen + 7219)) ∧ (m ∉ Y.C → let d := cut (e.front.take g.headerLen) (128 + 64 * m.val) 64
      d = zeros 64 ∨ (N m).seeds ≠ [] ∧ d = parcelDig Y.O (keyDig Y.O (Y.O.kemKey (N m).seeds[j.val]!)) e.parcel ∧
        Y.O.decaps (N m).seeds[j.val]! (e.parcel.take 1568) = e.secret)
structure Holds (g : Group) (L : List Input) (lv : Fin Y.U → Bytes) (t : Kept Y) (v : Vault Y) : Prop where
  (whole : ¬ v.Broken)
  (pool : ∀ e ∈ t.hall.pool, ∀ x, e.2 = .greeted x → ∃ k, Keyed v x.once k ∧ x.life = keyDig Y.O k.1)
  (apart : ∀ (i j : ℕ) u u' x x', t.hall.pool[i]? = some (u, .greeted x) → t.hall.pool[j]? = some (u', .greeted x') → x.life = x'.life → i = j)
  (known : ∀ k ∈ v.onces, ("freshet/ek", k.1) ∈ L)
  (named : ∀ κ x, t.hall.names κ = some x → (lv κ).length = 64 * Y.s.n ∧ x = sessionId Y.O g.mark (lv κ) (shapeOf (Y.sh κ)) ∧
    ("freshet/session", g.mark ++ lv κ ++ (shapeOf (Y.sh κ)).bytes) ∈ L)
  (used : ∀ κ l, (t.notes κ l).seeds ≠ [] → (∃ k ∈ v.onces, keyDig Y.O k.1 = cut (lv κ) (64 * l.val) 64) ∧
    ∀ e ∈ t.hall.pool, ∀ x, e.2 = .greeted x → x.life ≠ cut (lv κ) (64 * l.val) 64)
  (loc : ∀ κ l, Loc g v (lv κ) (t.notes κ) l (t.hall.proc κ l) ∧ (t.hall.proc κ l ≠ .idle → (t.notes κ l).seeds ≠ []))
  (seeds : ∀ κ l, v.seeds κ l = if (t.notes κ l).seeds = [] then none else some fun i => (t.notes κ l).seeds[i.val]!)
  (sent : ∀ κ l, (∀ m, ∀ e ∈ (t.notes κ l).links m, ∃ y ∈ v.sent κ l, y.1 = e.sid ∧ y.2 m = some e.secret) ∧
    ((v.sent κ l).isSome → 2 ≤ rank (t.hall.proc κ l)))
  (unhit : ∀ κ l, ∀ y ∈ v.sent κ l, ∀ m ∉ Y.C, ∀ z ∈ y.2 m, ∀ x ∈ v.tried, x ∉ hidden Y.O y.1 (l + 1) (m + 1) z)
  (tags : ∀ e d, (e, false, d) ∈ v.tagged → d ∈ (t.notes e.1 e.2.1).echoed)
  (stamps : ∀ e y, (e, true, y) ∈ v.tagged → 5 ≤ rank (t.hall.proc e.1 e.2.1) ∧ ∃ k ∈ v.key e, (t.notes e.1 e.2.1).columns e.2.2 = y ++ stamp Y.O k y)
  (sealed : ∀ e ∈ v.sealed, ∃ κ j, ∃ u ∈ (t.notes κ j).links j, e.2 = sealedText Y.O g u.sid (j + 1) u.front)
  (fronts : ∀ κ j m, ∀ e ∈ (t.notes κ j).links m, Front g (t.notes κ) j m e)
variable {g : Group} {L L' : List Input} {lv : Fin Y.U → Bytes} {t t' : Kept Y} {v v' : Vault Y} {κ : Fin Y.U} {l : Party Y}
theorem Holds.mono (h : Holds g L lv t v) (s : L ⊆ L') : Holds g L' lv t v :=
  { h with known := fun k c => s (h.known k c), named := fun κ x c => ⟨(h.named κ x c).1, (h.named κ x c).2.1, s (h.named κ x c).2.2⟩ }
/-- A state with the same hall and notes. -/
theorem Holds.same (h : Holds g L lv t v) (e : t'.hall = t.hall) (e' : t'.notes = t.notes) : Holds g L lv t' v :=
  ⟨h.whole, e ▸ h.pool, e ▸ h.apart, h.known, e ▸ h.named, e ▸ e' ▸ h.used, e ▸ e' ▸ h.loc, e' ▸ h.seeds, e ▸ e' ▸ h.sent, h.unhit, e' ▸ h.tags,
    e ▸ e' ▸ h.stamps, e' ▸ h.sealed, e' ▸ h.fronts⟩
theorem Loc.keep {N N' : Party Y → Notes Y} {lv x} (h : Loc g v lv N l x) (once : ∀ o k, Keyed v o k → Keyed v' o k)
    (own : (N' l).seeds = (N l).seeds ∧ (N l).hashed ⊆ (N' l).hashed) (seeds : ∀ j, (N j).seeds ≠ [] → (N' j).seeds ≠ []) : Loc g v' lv N' l x := by
  have k : (N' l).keys g l = (N l).keys g l := by simp only [Notes.keys, own.1]
  cases x <;> try trivial
  · exact ⟨h.1, k ▸ h.2.1, h.2.2.imp (once _)⟩
  · exact ⟨k ▸ h.1, fun j hj => ⟨(h.2 j hj).1, (h.2 j hj).2.imp_right fun c => ⟨seeds j c.1, c.2⟩⟩⟩
  · exact h.imp fun _ c => ⟨own.2 c.1, c.2⟩
  · exact h.imp fun _ c => ⟨own.2 c.1, c.2⟩
theorem Front.keep {N N' : Party Y → Notes Y} {j m e} (h : Front g N j m e) (links : ∀ i, ∀ u ∈ (N j).links i, u ∈ (N' j).links i)
    (hashed : (N j).hashed ⊆ (N' j).hashed) (seeds : (N m).seeds ≠ [] → (N' m).seeds = (N m).seeds) : Front g N' j m e :=
  ⟨fun i => let ⟨u, a, b⟩ := h.1 i; ⟨u, links i u a, b⟩, List.Subset.trans h.2.1 hashed, h.2.2.1, fun c => (h.2.2.2 c).imp_right fun d => by rw [seeds d.1]; exact d⟩
/-- **A later call**, which leaves the pool, the names, the one-time keys and the seeds. -/
theorem Holds.later (h : Holds g L lv t v) {x : Local} {n : Notes Y} (hall : t'.hall = t.hall.put κ l x)
    (notes : t'.notes = update t.notes κ (update (t.notes κ) l n)) (whole : ¬ v'.Broken)
    (same : v'.onces = v.onces ∧ v'.seeds = v.seeds ∧ v'.tried = v.tried) (up : rank (t.hall.proc κ l) ≤ rank x) (idle : x ≠ .idle → t.hall.proc κ l ≠ .idle)
    (keeps : n.seeds = (t.notes κ l).seeds ∧ (t.notes κ l).hashed ⊆ n.hashed ∧ (t.notes κ l).echoed ⊆ n.echoed ∧
      (5 ≤ rank (t.hall.proc κ l) → n.columns = (t.notes κ l).columns) ∧ ∀ m, ∀ e ∈ (t.notes κ l).links m, e ∈ n.links m)
    (loc : Loc g v' (lv κ) (update (t.notes κ) l n) l x)
    (sent : (∀ κ' j, (κ', j) ≠ (κ, l) ∨ (v.sent κ l).isSome → v'.sent κ' j = v.sent κ' j) ∧ ((v'.sent κ l).isSome → 2 ≤ rank x) ∧
      (∀ y ∈ v'.sent κ l, ∀ m ∉ Y.C, ∀ z ∈ y.2 m, ∀ x ∈ v.tried, x ∉ hidden Y.O y.1 (l + 1) (m + 1) z) ∧ ∀ m, ∀ e ∈ n.links m,
        (∃ y ∈ v'.sent κ l, y.1 = e.sid ∧ y.2 m = some e.secret) ∧ Front g (update (t.notes κ) l n) l m e)
    (tagged : ∀ e ∈ v'.tagged, e ∈ v.tagged ∨ ∃ j, e.1 = (κ, l, j) ∧ if e.2.1 then 5 ≤ rank x ∧ ∃ k ∈ v'.key e.1, n.columns j = e.2.2 ++ stamp Y.O k e.2.2
      else e.2.2 ∈ n.echoed)
    (sealed : ∀ e ∈ v'.sealed, e ∈ v.sealed ∨ ∃ u ∈ n.links l, e.2 = sealedText Y.O g u.sid (l + 1) u.front) : Holds g L lv t' v' := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := keeps
  have own : t'.notes κ l = n := by rw [notes, update_at]
  have away {κ' j} (c : (κ', j) ≠ (κ, l)) : t'.notes κ' j = t.notes κ' j ∧ t'.hall.proc κ' j = t.hall.proc κ' j := by
    rw [notes, hall]; exact ⟨update_away _ _ c, update_away _ _ c⟩
  have here : t'.hall.proc κ l = x := by rw [hall, hall_put]
  have ses : t'.notes κ = update (t.notes κ) l n := by rw [notes, update_self]
  have all (κ' j) : (t'.notes κ' j).seeds = (t.notes κ' j).seeds ∧ (t.notes κ' j).hashed ⊆ (t'.notes κ' j).hashed ∧
      (t.notes κ' j).echoed ⊆ (t'.notes κ' j).echoed ∧ rank (t.hall.proc κ' j) ≤ rank (t'.hall.proc κ' j) ∧
      (5 ≤ rank (t.hall.proc κ' j) → (t'.notes κ' j).columns = (t.notes κ' j).columns) ∧ ∀ m, ∀ e ∈ (t.notes κ' j).links m, e ∈ (t'.notes κ' j).links m := by
    by_cases c : (κ', j) = (κ, l)
    · cases c; rw [own, here]; exact ⟨k1, k2, k3, up, k4, k5⟩
    · rw [(away c).1, (away c).2]; exact ⟨rfl, fun _ => id, fun _ => id, le_rfl, fun _ => rfl, fun _ _ => id⟩
  have keyed (o k) : Keyed v o k → Keyed v' o k := fun c => ⟨c.1, same.1 ▸ c.2⟩
  have pool : t'.hall.pool = t.hall.pool ∧ t'.hall.names = t.hall.names := by rw [hall]; exact ⟨rfl, rfl⟩
  refine ⟨whole, fun e he x hx => (h.pool e (pool.1 ▸ he) x hx).imp fun k c => ⟨keyed _ _ c.1, c.2⟩, pool.1 ▸ h.apart, same.1 ▸ h.known, pool.2 ▸ h.named,
    fun κ' j c => same.1 ▸ pool.1 ▸ h.used κ' j ((all κ' j).1 ▸ c), fun κ' j => ?_, fun κ' j => by rw [same.2.1, (all κ' j).1, h.seeds], fun κ' j => ?_,
    fun κ' j => ?_, fun e d c => ?_, fun e y c => ?_, fun e c => ?_, fun κ' j m e c => ?_⟩
  · by_cases c : (κ', j) = (κ, l)
    · cases c; rw [here, own, ses, k1]; exact ⟨loc, fun c => (h.loc κ l).2 (idle c)⟩
    · rw [(away c).2]
      exact ⟨(h.loc κ' j).1.keep keyed ⟨(all κ' j).1, (all κ' j).2.1⟩ fun i d => (all κ' i).1 ▸ d, fun d => (all κ' j).1 ▸ (h.loc κ' j).2 d⟩
  · by_cases c : (κ', j) = (κ, l)
    · cases c; rw [here, own]; exact ⟨fun m e c => (sent.2.2.2 m e c).1, sent.2.1⟩
    · rw [(away c).1, (away c).2, sent.1 _ _ (.inl c)]; exact h.sent κ' j
  · rw [same.2.2]
    by_cases c : (κ', j) = (κ, l)
    · cases c; exact sent.2.2.1
    · rw [sent.1 _ _ (.inl c)]; exact h.unhit κ' j
  · rcases tagged _ c with c | ⟨j, rfl, c⟩
    · exact (all _ _).2.2.1 (h.tags e d c)
    · exact own ▸ c
  · rcases tagged _ c with c | ⟨j, rfl, c⟩
    · obtain ⟨a, k, hk, b⟩ := h.stamps e y c
      refine ⟨a.trans (all _ _).2.2.2.1, k, ?_, by rw [(all _ _).2.2.2.2.1 a, b]⟩
      rw [Vault.key] at hk ⊢
      rwa [sent.1 _ _ ?_]
      by_cases d : (e.1, e.2.1) = (κ, l)
      · cases d
        refine .inr ?_
        revert hk; split; · nofun
        cases v.sent e.1 e.2.1 <;> simp
      · exact .inl d
    · rw [here, own]; exact c
  · rcases sealed e c with c | ⟨u, a, b⟩
    · obtain ⟨κ', j, u, a, b⟩ := h.sealed e c
      exact ⟨κ', j, u, (all _ _).2.2.2.2.2 _ _ a, b⟩
    · exact ⟨κ, l, u, own ▸ a, b⟩
  · by_cases d : (κ', j) = (κ, l)
    · cases d; rw [ses]; exact (sent.2.2.2 m e (own ▸ c)).2
    · exact (h.fronts κ' j m e ((away d).1 ▸ c)).keep (all _ _).2.2.2.2.2 (all _ _).2.1 fun _ => (all _ _).1
/-- A later call that is no dealing. -/
theorem Holds.plain (h : Holds g L lv t v) {x : Local} {n : Notes Y} (hall : t'.hall = t.hall.put κ l x)
    (notes : t'.notes = update t.notes κ (update (t.notes κ) l n)) (whole : ¬ v'.Broken)
    (same : v'.onces = v.onces ∧ v'.seeds = v.seeds ∧ v'.tried = v.tried ∧ v'.sent = v.sent ∧ v'.sealed = v.sealed)
    (up : rank (t.hall.proc κ l) ≤ rank x) (idle : x ≠ .idle → t.hall.proc κ l ≠ .idle)
    (keeps : n.seeds = (t.notes κ l).seeds ∧ (t.notes κ l).hashed ⊆ n.hashed ∧ (t.notes κ l).echoed ⊆ n.echoed ∧
      (5 ≤ rank (t.hall.proc κ l) → n.columns = (t.notes κ l).columns) ∧ n.links = (t.notes κ l).links)
    (loc : Loc g v' (lv κ) (update (t.notes κ) l n) l x)
    (tagged : ∀ e ∈ v'.tagged, e ∈ v.tagged ∨ ∃ j, e.1 = (κ, l, j) ∧ if e.2.1 then 5 ≤ rank x ∧ ∃ k ∈ v'.key e.1, n.columns j = e.2.2 ++ stamp Y.O k e.2.2
      else e.2.2 ∈ n.echoed) : Holds g L lv t' v' := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := keeps
  refine h.later hall notes whole ⟨same.1, same.2.1, same.2.2.1⟩ up idle ⟨k1, k2, k3, k4, fun _ _ => k5 ▸ id⟩ loc ?_ tagged fun e c => .inl (same.2.2.2.2 ▸ c)
  rw [same.2.2.2.1, k5]
  refine ⟨fun _ _ _ => rfl, fun c => ((h.sent κ l).2 c).trans up, h.unhit κ l, fun m e c => ⟨(h.sent κ l).1 m e c, (h.fronts κ l m e c).keep ?_ ?_ fun _ => ?_⟩⟩
  · rw [update_self, k5]; exact fun _ _ => id
  · rwa [update_self]
  · by_cases d : m = l
    · rw [d, update_self, k1]
    · rw [update_of_ne d]

/-! ## Calls of the vault, one for each party -/
variable {α : Type} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {m : Dealing.State Y.G}
theorem above_each {n : ℕ} {f : Fin n → Above Y α} {w : Fin n → α} (S : Vault Y → Vault Y → Prop) (D : Fin n → Vault Y → Prop) (refl : ∀ v, S v v)
    (trans : ∀ u v w, S u v → S v w → S u w) (mono : ∀ j u v, S u v → D j u → D j v)
    (h : ∀ j u, S v u → ∃ u', above T a k (f j) m u = PMF.pure ((w j, m), u') ∧ S u u' ∧ D j u') :
    ∃ v', above T a k (each n f) m v = PMF.pure ((w, m), v') ∧ S v v' ∧ ∀ j, D j v' := by
  induction n generalizing v with
  | zero => exact ⟨v, congrArg (fun x => PMF.pure ((x, m), v)) (Subsingleton.elim ..), refl v, fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨u, e, s, d⟩ := h 0 v (refl v)
    obtain ⟨u', e', s', d'⟩ := ih (f := fun i => f i.succ) (w := fun i => w i.succ) (fun i => D i.succ) (fun j => mono _) fun j x c => h _ x (trans _ _ _ s c)
    refine ⟨u', ?_, trans _ _ _ s s', fun j => by cases j using Fin.cases; exacts [mono _ _ _ s' d, d' _]⟩
    rw [each_succ, above_bind, e, PMF.pure_bind, above_bind, e', PMF.pure_bind, above_pure]
    exact congrArg (fun x => PMF.pure ((x, m), u')) (Fin.cons_self_tail w)
/-- Tests change the mark of false tags alone, and new tags meet P. -/
def Tested (v v' : Vault Y) : Prop := ∃ p, v' = { v with faked := p } ∧ (v.faked → p)
def Tagged (P : At Y × Bool × Bytes → Prop) (v v' : Vault Y) : Prop := ∃ M, v' = { v with tagged := M ++ v.tagged } ∧ ∀ e ∈ M, P e
theorem tested_each {f : Party Y → Above Y α} {w : Party Y → α} {D : Party Y → Prop}
    (h : ∀ j p, ∃ p', above T a k (f j) m { v with faked := p } = PMF.pure ((w j, m), { v with faked := p' }) ∧ (p ∨ D j → p')) :
    ∃ p, above T a k (each Y.s.n f) m v = PMF.pure ((w, m), { v with faked := p }) ∧ (v.faked ∨ (∃ j, D j) → p) := by
  obtain ⟨_, e, ⟨p, rfl, s⟩, d⟩ := above_each (T := T) (a := a) (k := k) (m := m) (v := v) (f := f) (w := w) Tested (fun j u => D j → u.faked)
    (fun v => ⟨_, rfl, id⟩) (fun _ _ _ ⟨_, e, c⟩ ⟨_, e', c'⟩ => ⟨_, by rw [e', e], fun x => c' (e ▸ c x)⟩)
    (fun _ _ _ ⟨_, e, c⟩ d x => e ▸ c (d x)) fun j _ ⟨p, e, _⟩ => by
      obtain ⟨p', e', c⟩ := h j p
      exact e ▸ ⟨_, e', ⟨p', rfl, fun x => c (.inl x)⟩, fun x => c (.inr x)⟩
  exact ⟨p, e, fun c => c.elim s fun ⟨j, c⟩ => d j c⟩
theorem tagged_each {f : Party Y → Above Y α} {w : Party Y → α} {P : At Y × Bool × Bytes → Prop}
    (h : ∀ j M, ∃ M', above T a k (f j) m { v with tagged := M } = PMF.pure ((w j, m), { v with tagged := M' ++ M }) ∧ ∀ e ∈ M', P e) :
    ∃ M, above T a k (each Y.s.n f) m v = PMF.pure ((w, m), { v with tagged := M ++ v.tagged }) ∧ ∀ e ∈ M, P e := by
  obtain ⟨_, e, ⟨M, rfl, s⟩, -⟩ := above_each (T := T) (a := a) (k := k) (m := m) (v := v) (f := f) (w := w) (Tagged P) (fun _ _ => True)
    (fun v => ⟨[], rfl, nofun⟩) (fun _ _ _ ⟨M, e, c⟩ ⟨M', e', c'⟩ => ⟨M' ++ M, by rw [e', e, List.append_assoc],
      fun x hx => (List.mem_append.1 hx).elim (c' x) (c x)⟩) (fun _ _ _ _ _ => trivial) fun j _ ⟨M, e, _⟩ => by
      obtain ⟨M', e', c⟩ := h j (M ++ v.tagged)
      exact e ▸ ⟨_, e', ⟨M', rfl, c⟩, trivial⟩
  exact ⟨M, e, s⟩

end Refine.Freshet.Whole.Links
