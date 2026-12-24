import Refine.Freshet.Proof.Carry.Vouch.Voter
import Refine.Freshet.Proof.Carry.Vouch.Decoded
/-! # The reduction's service of a vouch -/
noncomputable section
namespace Refine.Freshet.Whole.Vouch
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals SeedsFit)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}
open Oracle Refine.Freshet.Prepare.Laying
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {g : Group} {κ : Fin Y.U} {l : Party Y} {π : Dealing.Plan Y.G} {x z : Prepare.Opened}
  {req : Bytes} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {R : Fresh Y} {c : Ask} {columns : List Bytes}

def spots (κ : Fin Y.U) (π : Dealing.Plan Y.G) (req : Bytes) : List (Point Y.G) :=
  (List.finRange Y.K).flatMap fun c => (List.finRange (Y.s.f + 1)).map fun j => spot κ π req c j
def offsets (l : Party Y) (z : Prepare.Opened) (rows : List Vals) (p k : ℕ) (y : F) : F := if l.val + 1 ∉ z.base then
  Locks.evalRow (fun e : Fin (Y.s.f + 1) => ofVals rows[e.val]! (36 * p + 9 * k)) y - ofVals z.rows[0]! (36 * p + 9 * k) else 0
def keptAfter (t : Kept Y) (κ : Fin Y.U) (l : Party Y) (keys : Fin Y.K → Vec 6 Fq) (body : Bytes) (rows : ℕ → ℕ → F → F) : Kept Y := { t with
  keys := update t.keys κ (update (t.keys κ) l keys), vouched := (κ, l, body) :: t.vouched, rows := update t.rows κ (update (t.rows κ) l rows) }
variable (κ l t z req) in
/-- The moves in the model after a vouch that passed. -/
def tells (tb : Bytes) {α : Type} (v : α) : Below Y α :=
  (each Y.K fun i => discard (ask κ l (.key i (opsOf Y req i)))) >>= fun _ => ask κ l (.table (entriesIn Y tb) tb) >>= fun _ =>
    (if l.val + 1 ∉ z.base then discard (ask κ l (decodeAsk t κ l z)) else pure ()) >>= fun _ =>
    (each Y.K fun i => discard (ask κ l (.vouch i))) >>= fun _ => pure v
variable (g κ l R t z c req columns) in
/-- The service once the tables are fetched. -/
def closing (O : Oracles) (keys : Fin Y.K → Vec 6 Fq) (tb : Bytes) : Below Y (Served Y) :=
  let y := under g κ l R O (.opened z) c
  match y.1 with
  | .voter τ h => if ∃ e ∈ t.vouched, e.1 ≠ κ ∧ e.2.2.take 64 = τ.tab then pure (plainly (.gone, none) { t with met := True }) else
    tells κ l z req t tb (y.1, y.2, none, 0, keptAfter t κ l keys (τ.tab ++ τ.terms.bytes)
      (offsets l z ((z.decodeRows O g columns (cut h.bytes 65 32)).toOption.getD [])))
  | _ => pure (plainly y t)
theorem vouches_eq (hπ : (t.notes κ l).plan = some π) : vouches g κ l R t z c req columns =
    fetch (blank Y) (spots κ π req) >>= fun T₁ => let keys := keyVectors (tabled g.a T₁ κ (t.notes κ l).sid [] 0 fun _ _ => none) z req
    fetch T₁ [.tab κ π keys] >>= fun T₂ => let tb := tableBytes Y g.a z req keys
    fetch T₂ [tableSpot κ (T₂ (.tab κ π keys)) tb] >>= fun T₃ =>
      closing g κ l z req t R c columns (tabled g.a T₃ κ (t.notes κ l).sid [] (T₂ (.tab κ π keys)) (keptPads t κ l z)) keys tb := by
  unfold vouches
  simp only [hπ]
  refine bind_congr fun T₁ => bind_congr fun T₂ => bind_congr fun T₃ => ?_
  unfold closing keptPads tells keptAfter offsets
  dsimp only
  split <;> rename_i e <;> simp only [e]
  split
  · rfl
  · by_cases o : l.val + 1 ∉ z.base
    · simp only [if_pos o]; rfl
    · simp only [if_neg o]; rfl
/-- The fetched tables hold the true answers. -/
theorem fetched (hπ : (t.notes κ l).plan = some π) : ∃ T₁ T₃ : Y.Table,
    let keys := keyVectors (tabled g.a T₁ κ (t.notes κ l).sid [] 0 fun _ _ => none) z req; let tb := tableBytes Y g.a z req keys
    let pd : Dig := T (.tab κ π keys)
    (∀ c j, T₁ (spot κ π req c j) = T (spot κ π req c j)) ∧ (∀ c j, T₃ (spot κ π req c j) = T (spot κ π req c j)) ∧
    T₃ (tableSpot κ pd tb) = T (tableSpot κ pd tb) ∧ below T a k (vouches g κ l R t z c req columns) m =
      below T a k (closing g κ l z req t R c columns (tabled g.a T₃ κ (t.notes κ l).sid [] pd (keptPads t κ l z)) keys tb) m := by
  have mem (c j) : spot κ π req c j ∈ spots κ π req :=
    List.mem_flatMap.2 ⟨c, List.mem_finRange c, List.mem_map.2 ⟨j, List.mem_finRange (n := Y.s.f + 1) j, rfl⟩⟩
  rw [vouches_eq hπ, below_then (below_fetch T a k _ _ (fun y hy => by
    obtain ⟨c, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    trivial) m)]
  dsimp only
  rw [below_then (below_fetch T a k _ _ (fun y hy => by cases List.mem_singleton.1 hy; trivial) m),
    below_then (below_fetch T a k _ _ (fun y hy => by cases List.mem_singleton.1 hy; trivial) m)]
  simp only [List.mem_singleton, if_true]
  refine ⟨_, _, fun c j => if_pos (mem c j), fun c j => ?_, if_pos rfl, rfl⟩
  simp only [if_pos (mem c j), ite_self]

/-- The model's party forms keys and table, decodes if it is outside the base, and vouches. -/
theorem tells_run (hl : l ∉ Y.C) (hp : m.HoldsPlan κ l π) (hd : m.HoldsDeal κ l π.deal) (h0 : (m.proc κ l).keys = fun _ => none)
    (h1 : (m.proc κ l).table = none) (h2 : (m.proc κ l).rows = none) {τ : Table} (tb : Tabled T a κ π x req τ) (he : π.Entries (entriesOf τ))
    {P : (Fin Y.G.V → Fin 4 → Dealing.Row Y.G) → Prop} (dec : l.val + 1 ∉ z.base → ∀ m' : Dealing.State Y.G, m'.HoldsDeal κ l π.deal →
      (m'.proc κ l).got = (m.proc κ l).got → (m'.proc κ l).inbox = (m.proc κ l).inbox → (m'.proc κ l).rows = none →
      ∃ r, Common.fixed T (Dealing.act m' κ l a (decodeAsk t κ l z)) =
        PMF.pure ((some () : Option Unit), m'.put κ l { m'.proc κ l with rows := some r }) ∧ P r) {α : Type} (v : α) :
    let keys := keyFrom T κ π (opsOf Y req)
    ∃ rows V, (l.val + 1 ∉ z.base → ∃ r, rows = some r ∧ P r) ∧ m.vouched ⊆ V ∧
      (∀ c, (l, (PK.of a (keys c)).encode ++ (τ.tab ++ zeros c)) ∈ V) ∧ below T a k (tells κ l z req t (tableBytes Y a x req keys) v) m =
      PMF.pure (v, { m.put κ l { m.proc κ l with keys := fun c => some (keys c), table := some (fix 64 τ.tab, entriesOf τ), rows := rows } with
        vouched := V }) := by
  intro keys
  obtain ⟨e1, e2, -⟩ := tb.tab
  have e3 : fix 64 τ.tab = (T (tableSpot κ (T (.tab κ π keys)) (tableBytes Y a x req keys)) : Dig) := by rw [e1]; exact fix_ofFn _
  rw [tells, below_then (keys_run hl hp h0 _ tb.fit), ← e2, below_then (table_run hl ((at_put _ _ _).holdsPlan hp) (keys := keys)
    (by rw [put_proc]) (by rw [put_proc]; exact h1) he _), put_put, put_proc]
  have e4 : (T (.g (.table (.ofFn (T (.tab κ π keys) : Dig) ++ tableBytes Y a x req keys) (Y.G.ents κ (entriesOf τ)))) : Dig) = fix 64 τ.tab := by
    rw [e3, e2]; rfl
  simp only [e4]
  have last (rows) := vouch_run (T := T) (a := a) (k := k) (keys := keys) (tab := fix 64 τ.tab) (entries := entriesOf τ) (κ := κ)
    (m := m.put κ l { m.proc κ l with keys := fun c => some (keys c), table := some (fix 64 τ.tab, entriesOf τ), rows := rows }) hl
    (by rw [put_proc]) (by rw [put_proc])
  have e5 : List.ofFn (fix 64 τ.tab) = τ.tab := by rw [e3, ← e1]
  simp only [e5] at last
  by_cases o : l.val + 1 ∉ z.base
  · obtain ⟨r, run, hr⟩ := dec o _ ((at_put (fun c => some (keys c)) (some (fix 64 τ.tab, entriesOf τ)) (m.proc κ l).rows).holdsDeal hd)
      (by rw [put_proc]) (by rw [put_proc]) (by rw [put_proc]; exact h2)
    rw [put_put, put_proc] at run
    obtain ⟨V, s1, s2, s3⟩ := last (some r)
    refine ⟨some r, V, fun _ => ⟨r, rfl, hr⟩, s1, s2, ?_⟩
    rw [if_pos o, below_then (below_discard ((below_ask T a k κ hl _ _).trans run)), below_then s3, below_pure]
  · obtain ⟨V, s1, s2, s3⟩ := last (m.proc κ l).rows
    refine ⟨(m.proc κ l).rows, V, fun c => absurd c o, s1, s2, ?_⟩
    rw [if_neg o, below_then (below_pure T a k _ _), below_then s3, below_pure]

/-- **Both runs of a vouch.** They refuse alike, or two marks meet, or both give a voter. -/
theorem served (ok : Y.Ok) (hg : g.s = Y.s) (ha : g.a = a) (hl : l ∉ Y.C) (facts : SessionFacts T a g κ s t m) (notes : s.notes = t.notes)
    (rel : OpenedRel T g κ l t m z x) (good : x.Ok g) {req : Slice U8} {columns : Refine.RangeKeys.Strings}
    (gen : Genuine g (t.notes κ) l (.opened x) (.vouch req columns)) : let c := Ask.vouch req columns
    let y := under g κ l R (oraclesFor g T a s κ l R (.opened x) c) (.opened x) c
    let run := below T a k (vouches g κ l R t z c (bytes req.val) (owned columns.val)) m
    (∃ e, y = (.gone, some (.error e)) ∧ run = PMF.pure (plainly y t, m)) ∨ run = PMF.pure (plainly (.gone, none) { t with met := True }, m) ∨
    ∃ τ hx hz keys rows ks tb rs V,
      let m' : Dealing.State Y.G := { m.put κ l { m.proc κ l with keys := ks, table := some tb, rows := rs } with vouched := V }
      y = (.voter τ hx, some (.ok ([τ.bytes], some (stringOf g (l + 1) (vouchBody g.m τ.tab τ.terms))))) ∧
      run = PMF.pure ((.voter τ hz, y.2, none, 0, keptAfter t κ l keys (τ.tab ++ τ.terms.bytes) rows), m') ∧
      (∀ e ∈ t.vouched, e.2.2.take 64 = τ.tab → e.1 = κ) ∧ m.vouched ⊆ V ∧ (∀ c, (l, (PK.of a (keys c)).encode ++ (τ.tab ++ zeros c)) ∈ V) ∧
      ∀ t' : Kept Y, t'.keys κ l = keys → t'.rows κ l = rows → (κ, l, τ.tab ++ τ.terms.bytes) ∈ t'.vouched → t'.sent κ l = t.sent κ l →
        VoterRel T a κ l t' m' τ hz hx := by
  intro c y run
  obtain ⟨π, hπ, hp, hd, -, -, base, size, -, -, -, -, cols, rows, h0, h1, h2⟩ := rel.plan
  obtain ⟨sx, sz, kn⟩ := opened_sizes ok hg rel good hπ
  obtain ⟨e1, -, e2, e3, e4, e5, e6, -, e7⟩ := rel.same
  have es : x.session = ⟨g.mark, l + 1, shapeOf (Y.sh κ), (t.notes κ l).sid⟩ := rel.session
  have sid : (t.notes κ l).sid = x.session.sid := by rw [es]
  obtain ⟨T₁, T₃, f1, f3, ft, go⟩ := fetched (T := T) (a := a) (k := k) (g := g) (R := R) (z := z) (c := c) (req := bytes req.val)
    (columns := owned columns.val) (m := m) hπ
  rw [ha, sid] at ft go
  have fx : Fair (truePads s κ l x) := (only_pads _ _).mono
  have fz : Fair (keptPads t κ l z) := (only_pads _ _).mono
  obtain ⟨both, tabled'⟩ := tabulate_both ok hg ha fx fz kn sx (by rw [es]) ⟨e1, e2, e3, e4, e5, e6, by simpa using congrArg List.length e7⟩ f1 f3 ft
  have eO : oraclesFor g T a s κ l R (.opened x) c = tabled a T κ x.session.sid []
      (T (.tab κ π (keyVectors (tabled a T κ x.session.sid [] 0 fun _ _ => none) x (bytes req.val)))) (truePads s κ l x) := by
    simp only [oraclesFor, c, notes, sid, Option.mem_def.1 hπ, Option.elim]
    rw [notes, sid]; rfl
  have dec := decoded ok hg hl facts rel good hπ (req := req) (columns := columns) (T' := T₃) (sid := x.session.sid)
    (pd := T (.tab κ π (keyVectors (tabled a T κ x.session.sid [] 0 fun _ _ => none) x (bytes req.val))))
    (pd' := T (.tab κ π (keyVectors (tabled a T₁ κ x.session.sid [] 0 fun _ _ => none) z (bytes req.val))))
  have ox := (tabled_fixed (a := a) (T := T) (κ := κ) (sid := x.session.sid) (own := [])
    (pd := T (.tab κ π (keyVectors (tabled a T κ x.session.sid [] 0 fun _ _ => none) x (bytes req.val)))) fx).onceSeed
  have oz := (tabled_fixed (a := a) (T := T₃) (κ := κ) (sid := x.session.sid) (own := [])
    (pd := T (.tab κ π (keyVectors (tabled a T₁ κ x.session.sid [] 0 fun _ _ => none) z (bytes req.val)))) fz).onceSeed
  rw [← eO] at both tabled' dec ox
  simp only [y, run, go, closing]
  clear go ft eO y run
  generalize oraclesFor g T a s κ l R (.opened x) c = O at *
  generalize tabled a T₃ _ _ _ _ _ = O' at *
  generalize keyVectors (tabled a T₁ _ _ _ _ _) z _ = keys at *
  simp only [under, c, step_eq, both]
  cases ht : tabulate O g x (bytes req.val) with
  | error e => exact .inl ⟨e, rfl, rfl⟩
  | ok τ =>
  obtain ⟨rfl, tb⟩ := tabled' τ ht
  have mb : l.val + 1 ∈ z.base ↔ l ∈ π.deal.base := by rw [e4, base]; exact mem_base
  have me : x.session.me - 1 = l.val := by rw [es]; rfl
  have pos : ∀ r : Fin Y.G.V → Fin 4 → F, rowVals r ≠ [] := fun r e => by
    have := rowVals_length r
    have := Nat.mul_pos ok.keys.1 ok.keys.2
    simp only [e, List.length_nil, Dealing.Setting.V] at *; omega
  have own : onceSeed O' = onceSeed O := oz.trans ox.symm
  generalize eo : onceSeed O (.ofFn R.seed) (bytes (Y.lasting l).val) τ.tab x.session.me = u
  have two : (∃ e, rowsFor O g x (owned columns.val) u = .error e ∧ rowsFor O' g z (owned columns.val) u = .error e) ∨
      ∃ X Z, rowsFor O g x (owned columns.val) u = .ok X ∧ rowsFor O' g z (owned columns.val) u = .ok Z ∧ X.length = Y.s.f + 1 ∧
        Z.length = Y.s.f + 1 ∧
        let P (r : Fin Y.G.V → Fin 4 → Dealing.Row Y.G) : Prop := ∀ (v : Fin Y.G.V) (c : Fin 4) (y : F),
          Locks.evalRow (fun e : Fin (Y.s.f + 1) => ofVals X[e.val]! (36 * v.val + 9 * c.val)) y = Locks.evalRow (r v c) y +
            offsets l z ((z.decodeRows O' g (owned columns.val) u).toOption.getD []) v c y
        (l ∈ π.deal.base → P (coinsOf T κ l).rows) ∧ (l.val + 1 ∉ z.base → ∀ m' : Dealing.State Y.G, m'.HoldsDeal κ l π.deal →
          (m'.proc κ l).got = (m.proc κ l).got → (m'.proc κ l).inbox = (m.proc κ l).inbox → (m'.proc κ l).rows = none →
          ∃ r, Common.fixed T (Dealing.act m' κ l a (decodeAsk t κ l z)) =
            PMF.pure ((some () : Option Unit), m'.put κ l { m'.proc κ l with rows := some r }) ∧ P r) := by
    simp only [rowsFor, e1, me, (cols l).1, (cols l).2.1]
    by_cases o : l ∈ π.deal.base
    · simp only [if_pos o, if_neg (pos _)] at rows ⊢
      refine .inr ⟨_, _, rfl, rfl, by simp [rows.2], by simp [rows.1], fun _ v c y => ?_, fun n => absurd (mb.2 o) n⟩
      rw [offsets, if_neg (not_not.2 (mb.2 o)), add_zero, rows.2]
      congr 1
      funext e
      rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact e.is_lt), List.getElem_ofFn, ofVals_rowVals ok]
    · simp only [if_neg o, if_true]
      refine (dec o gen u).imp id fun ⟨X, Z, d1, d2, d3, d4, d5⟩ => ⟨X, Z, d1, d2, d3, d4, fun n => absurd n o, fun n => ?_⟩
      simp only [offsets, if_pos n, d2]
      exact d5
  simp only [own, e1, eo]
  rcases two with ⟨e, r1, r2⟩ | ⟨X, Z, r1, r2, lx, lz, inside, outside⟩
  · simp only [r1, r2]; exact .inl ⟨e, rfl, rfl⟩
  obtain ⟨hx, wx⟩ := wrote sx ht tb.ok.2.2.2 (eo ▸ r1) (hg ▸ lx)
  obtain ⟨hz, wz⟩ := wrote (seed := .ofFn R.seed) (lasting := bytes (Y.lasting l).val) sz (both.trans ht) tb.ok.2.2.2
    (by rw [own, e1, eo]; exact r2) (hg ▸ lz)
  rw [own, e1, eo] at wz
  rw [eo] at wx
  simp only [r1, r2, wx.load, wz.load, wz.own]
  by_cases met : ∃ e ∈ t.vouched, e.1 ≠ κ ∧ e.2.2.take 64 = τ.tab
  · rw [if_pos met]; exact .inr (.inl rfl)
  have sh := sizes ok hg κ
  obtain ⟨rs, V, hr, s1, s2, s3⟩ := tells_run (k := k) hl hp hd h0 h1 h2 tb (entries_fit tb.ok.1 (by rw [tb.tab.2.2, es]; exact sh.views)
    (by rw [tb.tab.2.2, es]; exact sh.span) (size ▸ tb.few)).1 outside _
  have zt : tableBytes Y a z (bytes req.val) = tableBytes Y a x (bytes req.val) := funext fun u => by simp only [tableBytes, e1, e4, e6]
  rw [if_neg met, zt]
  obtain ⟨v1, v3, sent⟩ := facts.unvoted l h1
  refine .inr (.inr ⟨τ, hx, hz, _, _, _, _, rs, V, rfl, s3, fun e he c => by_contra fun n => met ⟨e, he, n, c⟩, s1, s2, fun t' k1 k2 k3 k4 => ?_⟩)
  have deal := (at_put (κ := κ) (l := l) (fun c => some (keyFrom T κ π (opsOf Y (bytes req.val)) c)) (some (fix 64 τ.tab, entriesOf τ)) rs).holdsDeal hd
  by_cases o : l ∈ π.deal.base
  · exact voter ok hg rel hπ tb wx wz lx deal (put_proc _) (by rw [if_pos o]) (k2 ▸ inside o) k1 k3 (k4.trans sent) v1 v3
  · obtain ⟨r, rfl, sum⟩ := hr fun n => o (mb.1 n)
    exact voter ok hg rel hπ tb wx wz lx deal (put_proc _) (by rw [if_neg o]) (k2 ▸ sum) k1 k3 (k4.trans sent) v1 v3

end Refine.Freshet.Whole.Vouch
