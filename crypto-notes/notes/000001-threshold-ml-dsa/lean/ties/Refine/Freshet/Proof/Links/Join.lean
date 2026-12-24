import Refine.Freshet.Proof.Links.Take
/-! # Hello and Join on the vault -/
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
open Refine.RangeKeys.Bridge (ofFn_get)
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {m : Dealing.State Y.G} {s : State Y} {grp : prepare.shape.Group}
  {g : Group} {L : List Input} {lv : Fin Y.U → Bytes} {t t' : Kept Y} {v v' : Vault Y} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {c : Ask} {x : Local}

variable (T a k m g L κ l t v) in
def Drawn (x : Local) (c : Ask) : Prop :=
  Coupled (fun (r : Fresh Y × Served Y × Dealing.State Y.G) (w : Fresh Y × (Served Y × Dealing.State Y.G) × Vault Y) => Meets g L κ l t v x c r.1 w.1 r.2 w.2) 1 0
    ((Fresh.law Y).bind fun R => (below T a k (serves g κ l R t x c) m).map (R, ·))
    ((Fresh.law Y).bind fun R => (above T a k (covers g κ l R (strip t) (stripL (Y := Y) x) c) m v).map (R, ·))
theorem drawn_quiet (h : ∀ R, Quiet T a k m g L t v κ l R x c) : Drawn T a k m g L t v κ l x c :=
  ((Coupled.refl _).bind fun R _ e => e ▸ Coupled.map (h R)).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
theorem fresh_seed {β : Type} (f : Fresh Y → PMF β) : (Fresh.law Y).bind f = (Fresh.law Y).bind fun R => (unif Dig).bind fun d => f { R with seed := d } :=
  ext_mean fun F => by
    simp only [Fresh.law, mean_bind, mean_bind', mean_pure', mean_const]
    iterate 5 (rw [mean_comm]; refine congrArg _ (funext fun _ => ?_))
    exact mean_comm ..
/-- The vault draws the seed. -/
theorem drawn_seed (h : ∀ R, ∃ f : Dig → (Served Y × Dealing.State Y.G) × Vault Y, above T a k (covers g κ l R (strip t) (stripL (Y := Y) x) c) m v = (unif Dig).map f ∧
    ∀ d, ∃ r, serves g κ l { R with seed := d } t x c = pure r ∧ Meets g L κ l t v x c { R with seed := d } R (r, m) (f d)) : Drawn T a k m g L t v κ l x c := by
  rw [Drawn, fresh_seed]
  refine ((Coupled.refl _).bind fun R _ e => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  obtain ⟨f, e', h⟩ := h R
  rw [← e, e', PMF.map_comp, ← PMF.bind_pure_comp]
  refine ((Coupled.refl _).bind fun d _ e => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  obtain ⟨r, e', h⟩ := h d
  rw [← e, e', below_pure, PMF.pure_map]
  exact Coupled.pure h
/-- More waiting processes that have gone, or more one-time keys. -/
theorem Holds.pooled {L'} (H : Holds g L lv t v) (s : L ⊆ L') (hall : t'.hall.proc = t.hall.proc ∧ t'.hall.names = t.hall.names) (notes : t'.notes = t.notes) {K p}
    (np : ¬ p) (new : ∀ e ∈ K, ("freshet/ek", e.1) ∈ L') (pool : ∀ (i : ℕ) u (x : Greeted), t'.hall.pool[i]? = some (u, .greeted x) → t.hall.pool[i]? = some (u, .greeted x) ∨
      i = t.hall.pool.length ∧ ∃ kk, oneTime Y.O x.once = .ok kk ∧ K = [kk] ∧ x.life = keyDig Y.O kk.1 ∧ ∀ e ∈ v.onces, keyDig Y.O e.1 ≠ x.life) :
    Holds g L' lv t' { v with onces := v.onces ++ K, twin := p } := by
  have keyed (o kk) : Keyed v o kk → Keyed { v with onces := v.onces ++ K, twin := p } o kk := fun c => ⟨c.1, by rw [List.find?_append, c.2]; rfl⟩
  have old {i : ℕ} {u} {x : Greeted} (e : t.hall.pool[i]? = some (u, Local.greeted x)) : ∃ e ∈ v.onces, keyDig Y.O e.1 = x.life :=
    let ⟨kk, a, b⟩ := H.pool _ (List.mem_of_getElem? e) x rfl; ⟨kk, List.mem_of_find?_eq_some a.2, b.symm⟩
  refine ⟨fun c => c.elim np fun c => H.whole (.inr c), fun e he x hx => ?_, fun i j u u' x x' a b e => ?_,
    fun e c => (List.mem_append.1 c).elim (fun c => s (H.known e c)) (new e), hall.2 ▸ (H.mono s).named, fun κ j c => ?_,
    fun κ j => by rw [hall.1, notes]; exact ⟨(H.loc κ j).1.keep keyed ⟨rfl, fun _ => id⟩ fun _ => id, (H.loc κ j).2⟩, notes ▸ H.seeds, hall.1 ▸ notes ▸ H.sent,
    H.unhit, notes ▸ H.tags, hall.1 ▸ notes ▸ H.stamps, notes ▸ H.sealed, notes ▸ H.fronts⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    obtain ⟨u, _⟩ := e
    cases hx
    rcases pool i u x hi with c | ⟨-, kk, a, rfl, b, c⟩
    · exact (H.pool _ (List.mem_of_getElem? c) x rfl).imp fun _ c => ⟨keyed _ _ c.1, c.2⟩
    · refine ⟨kk, ⟨a, ?_⟩, b⟩
      rw [List.find?_append, List.find?_eq_none.2 fun e he d => c e he (by rw [b, of_decide_eq_true d])]; simp
  · rcases pool _ _ _ a with a | ⟨rfl, _, -, -, -, a⟩ <;> rcases pool _ _ _ b with b | ⟨rfl, _, -, -, -, b⟩
    · exact H.apart _ _ _ _ _ _ a b e
    · obtain ⟨y, hy, c⟩ := old a; exact (b y hy (c.trans e)).elim
    · obtain ⟨y, hy, c⟩ := old b; exact (a y hy (c.trans e.symm)).elim
    · rfl
  · obtain ⟨⟨kk, a, b⟩, c⟩ := H.used κ j (notes ▸ c)
    refine ⟨⟨kk, List.mem_append_left _ a, b⟩, fun ⟨u, _⟩ he x hx => ?_⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    cases hx
    rcases pool i u x hi with d | ⟨-, _, -, -, -, d⟩
    · exact c _ (List.mem_of_getElem? d) x rfl
    · exact fun e => d kk a (b.trans e.symm)
theorem early_same (h : t'.notes = t.notes) : Early t t' v := fun κ l m e he c => by rw [h, c] at he; cases he
theorem drawn_hello (H : Holds g L lv t v) (hg : g.s = Y.s) : Drawn T a k m g L t v κ l .idle .hello := drawn_seed fun R => by
  refine ⟨_, by rw [show covers g κ l R (strip t) (stripL (Y := Y) .idle) .hello = _ <$> keep (.life _) from rfl, above_map, above_keep, vault, Fix.map, Fix.sample, PMF.map_comp, PMF.map_comp], fun d => ⟨_, rfl, ?_⟩⟩
  have mem : l.val + 1 ∈ g.s.parties := Freshet.mem_parties.2 ⟨by omega, by rw [hg]; exact l.isLt⟩
  simp only [Function.comp, under, step, hello, if_neg (not_not.2 mem), onceSeed, List.append_assoc]
  generalize ho : bytesG Y.O "freshet/once" _ 32 = once
  have no (y : Local × Told) : (Frame.relayed g κ l { R with seed := d } t .idle .hello (plainly y t)).notes = t.notes := by
    simp only [Frame.relayed, Notes.after, update_eq_self]
  cases hk : Y.O.keygen 87 (fix 32 once) with
  | none =>
    simp only [oneTime, hk]
    refine .inr (.inr ⟨rfl, trivial, (if_pos trivial).mpr ⟨rfl, nofun, fun L' s _ => ⟨lv, H.pooled (t' := Frame.relayed g κ l _ t .idle .hello _) (K := []) s ⟨rfl, rfl⟩ (no _)
      (fun c => Or.elim c (fun c => H.whole (.inl c)) fun ⟨_, _, _, c, _⟩ => by cases c) (fun _ c => by cases c) fun i u x e => .inl ?_⟩, rfl, early_same (no _)⟩⟩)
    change (t.hall.pool ++ [(l, .gone)])[i]? = _ at e
    rw [List.getElem?_append] at e
    split at e
    · exact e
    · cases List.mem_singleton.1 (List.mem_of_getElem? e)
  | some kk =>
    have ot : oneTime Y.O once = .ok kk := by simp only [oneTime, hk]
    simp only [ot]
    by_cases tw : ∃ e ∈ v.onces, ∃ e' ∈ some kk, keyDig Y.O e.1 = keyDig Y.O e'.1
    · exact Or.inl (Or.inl (Or.inr tw))
    refine .inr (.inr ⟨rfl, trivial, (if_pos trivial).mpr ⟨?_, nofun, fun L' s last => ⟨lv, H.pooled (t' := Frame.relayed g κ l _ t .idle .hello _) (K := [kk]) s ⟨rfl, rfl⟩ (no _)
      (fun c => Or.elim c (fun c => H.whole (.inl c)) tw) (fun e c => last ?_) fun i u x e => ?_⟩, rfl, early_same (no _)⟩⟩)
    · simp only [stripV, plainly, next, Bind.bind, Except.bind, pure, Except.pure, stripL, pkOf, ot]; rfl
    · cases List.mem_singleton.1 c
      simp [Frame.relayed, Hall.leave, plainly, next, Bind.bind, Except.bind, pure, Except.pure, lifeOf, ot, Except.toOption]
    · change (t.hall.pool ++ [(l, .greeted _)])[i]? = _ at e
      rw [List.getElem?_append] at e
      split at e
      · exact .inl e
      · have := (List.getElem?_eq_some_iff.1 e).1
        cases List.mem_singleton.1 (List.mem_of_getElem? e)
        exact .inr ⟨by simp at this; omega, kk, ot, rfl, rfl, fun e he c => tw ⟨e, he, kk, rfl, c⟩⟩
/-- A Join that ends the process. -/
theorem meets_gone (H : Holds g L lv t v) {n lives r R'} (hx : x = .gone ∨ ∃ y, x = .greeted y) :
    Meets g L κ l t v x (.join n lives) R R' (plainly (.gone, r) t, m) ((plainly (.gone, r) (strip t), m), v) := by
  have no : (Frame.relayed g κ l R t x (.join n lives) (plainly (.gone, r) t)).notes = t.notes := by
    rcases hx with rfl | ⟨_, rfl⟩ <;> simp only [Frame.relayed, plainly, Notes.after, update_eq_self]
  refine .inr (.inr ⟨rfl, by rcases hx with rfl | ⟨_, rfl⟩ <;> trivial, (if_pos trivial).mpr ⟨rfl, by rintro ⟨_, _, _, _, ⟨⟩, _⟩, fun L' s _ => ⟨lv, ?_⟩, rfl, early_same no⟩⟩)
  have := H.pooled (t' := Frame.relayed g κ l R t x (.join n lives) (plainly (.gone, r) t)) (K := []) s (by simp only [Frame.relayed, Hall.leave, plainly, id]; split <;> exact ⟨rfl, rfl⟩) no
    (fun c => H.whole (.inl c)) nofun fun i u x e => .inl (by
      simp only [Frame.relayed, Hall.leave, plainly, id] at e
      split at e
      · rw [List.getElem?_set] at e
        split at e
        · split at e <;> cases e
        · exact e
      · exact e)
  rwa [List.append_nil] at this
theorem drawn_join (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (H : Holds (groupOf Y a grp) L lv t v) (nf : ¬ Faulty Y.O L) {n lives}
    (ask : ("freshet/session", (groupOf Y a grp).mark ++ bytes lives.val ++ (shapeOf (Y.sh κ)).bytes) ∈ L) :
    Drawn T a k m (groupOf Y a grp) L t v κ l (t.hall.enter id .idle .gone κ l (.join n lives)) (.join n lives) := by
  generalize hG : groupOf Y a grp = g at H ask
  have hs : g.s = Y.s := hG ▸ rfl
  obtain e | ⟨y, e, me, idle, pl, mk⟩ : t.hall.enter id .idle .gone κ l (.join n lives) = .gone ∨ ∃ y, t.hall.enter id .idle .gone κ l (.join n lives) = .greeted y ∧
      y.me = l + 1 ∧ t.hall.proc κ l = .idle ∧ t.hall.pool[n]? = some (l, .greeted y) ∧ y.group = g.mark := by
    have G := (entered (c := .join n lives) (κ := κ) h hg hl).1
    have rd := Simple.enter_read h hg hl n lives (κ := κ)
    refine (Simple.enter_join h hg n lives).imp rd.trans fun ⟨y, a, b, c, ⟨u, p⟩, d, e⟩ => ?_
    have i := (Simple.idle_iff (lifts h hg κ hl)).2 c
    obtain rfl : l = u := e.symm
    refine ⟨y, rd.trans a, b, i, ?_, ?_⟩
    · rw [← h.pool, List.getElem?_map, Option.mem_def.1 d, ← a]
      simp [Hall.enter, c, Option.mem_def.1 d, Option.filter]
    · generalize s.hall.enter Proc.read .idle .gone κ l (.join n lives) = p at G a
      cases p <;> cases a
      exact hG ▸ G.1
  · rw [e]; exact drawn_quiet fun R => Coupled.pure (meets_gone H (.inl rfl))
  rw [e]
  have none : (t.notes κ l).seeds = [] := by
    have := lifts h hg κ hl
    have i := (Simple.idle_iff this).1 idle
    rw [idle, i] at this
    exact this.2.2.2
  refine drawn_seed fun R => ?_
  simp only [stripL, covers, joinsMasked, serves, under, step, Greeted.join]
  by_cases c1 : ¬ (shapeOf (Y.sh κ)).Fits g ∨ (bytes lives.val).length ≠ 64 * g.s.n
  · simp only [if_pos c1]; exact ⟨_, (PMF.map_const ..).symm, fun d => ⟨_, rfl, meets_gone H (.inr ⟨_, rfl⟩)⟩⟩
  by_cases c2 : y.group ≠ g.mark ∨ cut (bytes lives.val) (64 * (y.me - 1)) 64 ≠ y.life
  · simp only [if_neg c1, if_pos c2]; exact ⟨_, (PMF.map_const ..).symm, fun d => ⟨_, rfl, meets_gone H (.inr ⟨_, rfl⟩)⟩⟩
  simp only [if_neg c1, if_neg c2, next]
  generalize hsid : sessionId Y.O y.group (bytes lives.val) (shapeOf (Y.sh κ)) = sid
  by_cases ad : (∀ κ' ≠ κ, t.hall.names κ' ≠ some sid) ∧ ∀ x ∈ t.hall.names κ, x = sid
  swap
  · rw [if_pos (by exact ad)]
    exact ⟨_, (PMF.map_const ..).symm, fun d => ⟨_, rfl, .inr (.inr ⟨rfl, trivial, (if_neg (by exact ad)).mpr ⟨ad, rfl, rfl⟩⟩)⟩⟩
  rw [if_neg (not_not.2 (by exact ad))]
  refine ⟨_, by rw [above_map, above_bind, above_keep, vault, if_neg (by rw [H.seeds, if_pos none]; nofun), Fix.map, Fix.sample, PMF.map_comp, PMF.bind_map,
    PMF.map_bind, ← PMF.bind_pure_comp]; exact congrArg _ (funext fun d => PMF.pure_map ..), fun d => ⟨_, rfl, ?_⟩⟩
  generalize hsd : (g.s.parties.map fun i => bytesG Y.O "freshet/kem" (.ofFn d ++ bytes (Y.lasting l).val ++ sid ++ le 1 y.me ++ le 1 i) 64) = sd
  have sdf : sd = .ofFn fun i : Party Y => bytesG Y.O "freshet/kem" (.ofFn d ++ (bytes (Y.lasting l).val ++ sid ++ le 1 y.me) ++ le 1 (i + 1)) 64 := by
    rw [← hsd, Deal.parties_map hs]; simp only [List.append_assoc]
  have vl : (List.ofFn fun i : Party Y => if i ∈ Y.C then sd[i.val]! else Y.O.kemKey sd[i.val]!) = veil (Y := Y) sd :=
    List.ext_getElem (by simp [veil, sdf]) fun i h1 h2 => by
      have lt : i < sd.length := by simpa [veil] using h2
      simp only [List.getElem_ofFn, veil, List.getElem_mapIdx, getElem!_pos sd i lt]
      exact (ite_not ..).symm.trans (ite_congr (propext (fair_iff _).symm) (fun _ => rfl) fun _ => rfl)
  have ek : ∀ i ∈ g.s.parties, (if Fair Y (i - 1) then (veil (Y := Y) sd)[i - 1]! else Y.O.kemKey (veil (Y := Y) sd)[i - 1]!) = Y.O.kemKey sd[i - 1]! := fun i hi => by
    split
    · rename_i c
      rw [veil, idx_get (by have := Freshet.mem_parties.1 hi; rw [sdf, List.length_ofFn, ← hs]; omega), if_pos c]
    · rw [veil_at ‹_›]
  have ne : sd ≠ [] := by rw [sdf]; exact List.ne_nil_of_length_pos (by rw [List.length_ofFn]; exact l.pos)
  refine .inr (.inr ⟨rfl, trivial, (if_pos (by exact ad)).mpr ⟨?_, by rintro ⟨_, _, _, _, ⟨⟩, _⟩, fun L' sub _ => ⟨update lv κ (bytes lives.val), ?_⟩, rfl, fun κ' j i e he c => ?_⟩⟩)
  · have sdg (i : Party Y) : bytesG Y.O "freshet/kem" (.ofFn d ++ (bytes (Y.lasting l).val ++ sid ++ le 1 y.me) ++ le 1 (i + 1)) 64 = sd[i.val]! := by rw [sdf, ofFn_get]
    simp only [Function.comp, sdg, vl, stripV, plainly, stripL]
    rw [List.flatMap_congr (f := fun i => if i = y.me then zeros 64 else keyDig Y.O _) fun i hi => by rw [ek i hi],
      List.flatMap_congr (l := List.filter ..) fun i hi => ek i (List.mem_filter.1 hi).1]
  swap
  · rw [(relayed_same (by rintro ⟨_, _, _, ⟨⟩, _⟩) κ' j).1, c] at he; cases he
  generalize hz : (⟨⟨y.group, y.me, shapeOf (Y.sh κ), sid⟩, bytes lives.val, y.once, sd, _⟩ : Joined) = z
  generalize ht : Frame.relayed g κ l _ t (.greeted y) (.join n lives) (plainly (.joined z, _) t) = t'
  have hall : t'.hall = { ({ t.hall with pool := t.hall.pool.set n (l, .gone) } : Hall Y Local).put κ l (.joined z) with names := update t.hall.names κ (some sid) } := by
    rw [← ht, ← hz]; exact if_pos ⟨idle, _, pl, rfl⟩
  have own : t'.notes κ l = { t.notes κ l with sid := sid, seeds := sd } := by rw [← ht, relayed_notes, ← hz]; rfl
  have away {κ' j} (c : (κ', j) ≠ (κ, l)) : t'.notes κ' j = t.notes κ' j ∧ t'.hall.proc κ' j = t.hall.proc κ' j :=
    ⟨ht ▸ relayed_away c, by rw [hall]; exact update_away _ _ c⟩
  have here : t'.hall.proc κ l = .joined z := by rw [hall]; exact update_at ..
  have old {κ' j} (c : (t.notes κ' j).seeds ≠ []) : update lv κ (bytes lives.val) κ' = lv κ' := by
    by_cases d : κ' = κ
    · subst d
      have nm := h.names ▸ ((facts h hg κ').named j c).1
      obtain ⟨-, b, i⟩ := H.named _ _ nm
      have := (Prod.mk.inj (same_of nf ask i (by rw [← mk]; exact hsid.trans ((ad.2 _ nm).symm.trans (mk ▸ b))))).2
      rw [update_self, List.append_cancel_left (List.append_cancel_right this)]
    · exact update_of_ne d ..
  have all (κ' j) : (t'.notes κ' j).links = (t.notes κ' j).links ∧ (t'.notes κ' j).hashed = (t.notes κ' j).hashed ∧ (t'.notes κ' j).echoed = (t.notes κ' j).echoed ∧
      ((t.notes κ' j).seeds ≠ [] → (t'.notes κ' j).seeds = (t.notes κ' j).seeds) := by
    by_cases c : (κ', j) = (κ, l)
    · cases c; rw [own]; exact ⟨rfl, rfl, rfl, fun c => (c none).elim⟩
    · rw [(away c).1]; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  have sub' {i : ℕ} {u} {x : Greeted} (e : t'.hall.pool[i]? = some (u, .greeted x)) : i ≠ n ∧ t.hall.pool[i]? = some (u, .greeted x) := by
    rw [hall] at e
    change (t.hall.pool.set n (l, .gone))[i]? = _ at e
    rw [List.getElem?_set] at e
    split at e
    · split at e <;> cases e
    · exact ⟨Ne.symm ‹_›, e⟩
  have mem {e : Party Y × Local} {x : Greeted} (he : e ∈ t'.hall.pool) (hx : e.2 = .greeted x) : ∃ i : ℕ, i ≠ n ∧ t.hall.pool[i]? = some (e.1, .greeted x) :=
    (List.getElem?_of_mem he).imp fun i c => sub' (hx ▸ c)
  obtain ⟨kk, keyed, life⟩ := H.pool _ (List.mem_of_getElem? pl) y rfl
  have lf : cut (bytes lives.val) (64 * l.val) 64 = y.life := by have := not_not.1 (not_or.1 c2).2; rwa [me] at this
  have unsent : v.sent κ l = .none := Option.not_isSome_iff_eq_none.1 fun c => by have := (H.sent κ l).2 c; rw [idle] at this; simp [rank] at this
  refine ⟨H.whole, fun e he x hx => let ⟨i, _, c⟩ := mem he hx; H.pool _ (List.mem_of_getElem? c) x rfl,
    fun i j u u' x x' a b => H.apart i j u u' x x' (sub' a).2 (sub' b).2, fun e c => sub (H.known e c), fun κ' x c => ?_, fun κ' j c => ?_, fun κ' j => ?_,
    fun κ' j => ?_, fun κ' j => ?_, H.unhit, fun e d c => (all _ _).2.2.1 ▸ H.tags e d c, fun e y c => ?_, fun e c => ?_, fun κ' j i e c => ?_⟩
  · rw [hall] at c
    by_cases d : κ' = κ
    · subst d
      rw [update_self]
      cases (update_self κ' (some sid) t.hall.names).symm.trans c
      exact ⟨hs ▸ not_not.1 (not_or.1 c1).2, mk ▸ hsid.symm, sub ask⟩
    · rw [update_of_ne d]
      exact (H.mono sub).named κ' x ((update_of_ne d _ t.hall.names).symm.trans c)
  · by_cases d : (κ', j) = (κ, l)
    · cases d
      rw [update_self, lf]
      exact ⟨⟨kk, List.mem_of_find?_eq_some keyed.2, life.symm⟩, fun e he x hx b => let ⟨i, ne, c⟩ := mem he hx; ne (H.apart _ _ _ _ _ _ c pl b)⟩
    · rw [(away d).1] at c
      rw [old c]
      exact ⟨(H.used κ' j c).1, fun e he x hx => let ⟨i, _, b⟩ := mem he hx; (H.used κ' j c).2 _ (List.mem_of_getElem? b) x rfl⟩
  · by_cases d : (κ', j) = (κ, l)
    · cases d
      rw [here, update_self, Loc, own, ← hz]
      exact ⟨⟨rfl, by simp only [Notes.keys, me], kk, keyed⟩, fun _ => ne⟩
    · rw [(away d).2, (away d).1]
      refine ⟨?_, (H.loc κ' j).2⟩
      by_cases i : t.hall.proc κ' j = .idle
      · rw [i]; trivial
      · rw [old ((H.loc κ' j).2 i)]
        exact (H.loc κ' j).1.keep (fun _ _ => id) (by rw [(away d).1]; exact ⟨rfl, fun _ => id⟩) fun i c => (all κ' i).2.2.2 c ▸ c
  · by_cases d : (κ', j) = (κ, l)
    · cases d
      rw [own, if_neg ne]
      exact (update_at ..).trans (congrArg some (funext fun i => by rw [sdf, ofFn_get]))
    · rw [(away d).1, ← H.seeds]; exact update_away _ _ d
  · rw [(all κ' j).1]
    refine ⟨(H.sent κ' j).1, fun c => ?_⟩
    by_cases d : (κ', j) = (κ, l)
    · cases d; exact absurd (c.symm.trans (congrArg Option.isSome unsent)) nofun
    · exact (away d).2 ▸ (H.sent κ' j).2 c
  · have := H.stamps e y c
    by_cases d : (e.1, e.2.1) = (κ, l)
    · cases d; rw [idle] at this; exact absurd this.1 (by simp [rank])
    · rwa [(away d).1, (away d).2]
  · obtain ⟨κ', j, u, a, b⟩ := H.sealed e c
    exact ⟨κ', j, u, (all κ' j).1 ▸ a, b⟩
  · exact (H.fronts κ' j i e ((all κ' j).1 ▸ c)).keep (fun _ _ => (all κ' j).1 ▸ id) ((all κ' j).2.1 ▸ fun _ => id) (all κ' i).2.2.2

end Refine.Freshet.Whole.Links
