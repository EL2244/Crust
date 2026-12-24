import Twins.HistoryFormat
import Twins.OneRecordPerNode
import Twins.VerifierCells
import Twins.ViewDerivations
import Twins.UnfoldingNestedTwins
/-! The unfolding theorem off the events, with history proofs in their own formats. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {U : HTy} {S : Sys T} {H : HSys T U} {Hs : List (HSys T U)} {D D' E D0 : L T} [Nonempty T.V]
theorem hist_run (Z : H.Sound S) {B B' : T.C → Option T.V} (c : S.Const B') (le : ∀ c v, B c = some v → B' c = some v)
    {s W} (va : S.valid s W) (t : ∀ q ∈ S.pairs s.id (S.Lam s.id W), ∃ v ∈ B q.1, S.ok q.2 v) :
    ∃ out : HNode T U → HCt T U, (∀ c ∈ H.hist s.id W, run B (H.ver S c) = some (out c)) ∧
      H.links s.id (S.Lam s.id W) = (H.hist s.id W).filterMap fun c => H.link c (out c) := by
  obtain ⟨out, a, b⟩ := Z.HGates (fun c => (B' c).getD (Classical.arbitrary _)) s W (fun p m => by rw [c p m]; rfl) va
    fun q m => by obtain ⟨v, x, y⟩ := t q m; rw [le _ _ x]; exact y
  refine ⟨out, fun c m => run_mono (fun y w e => ?_) (a c m), b⟩
  unfold on at e; split_ifs at e with i
  obtain ⟨q, m, rfl⟩ := i
  obtain ⟨v, x, -⟩ := t q m
  simp only [le _ _ x] at e; exact x.trans e
omit [Nonempty T.V]
theorem plus_ver (κ u) : (S.plus Hs).ver κ u = S.ver κ u := by
  have h1 : ∀ k d ms, (S.plus Hs).chain k d ms = S.chain k d ms := fun k d ms => by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [chain, ih]; rfl
  have h2 : ∀ k d c bs ss, (S.plus Hs).path k d c bs ss = S.path k d c bs ss := fun k d c bs => by
    induction bs with
    | nil => exact fun _ => rfl
    | cons b bs ih => rintro (_ | ⟨s, ss⟩); rfl; simp only [path, ih]; rfl
  have : ∀ k d, (S.plus Hs).opn k d u = S.opn k d u := fun k d => funext fun q => by simp only [opn, h2]; rfl
  simp only [ver, h1, this]; rfl
theorem EvH.ev (h : Free (S.EvH Hs) D) : Free S.Ev D := h.mono fun _ _ _ => .inl
theorem EvH.h (h : Free (S.EvH Hs) D) (m : H ∈ Hs) : Free (H.Ev S) D := h.mono fun _ _ _ e => .inr ⟨H, m, e⟩
def SettledH (S : Sys T) (Hs : List (HSys T U)) (D : L T) (u : Node T) : Prop :=
  ∃ o, S.Semi D u o ∧ (S.plus Hs).Seen (get D) (S.link u o.2)
theorem SettledH.of_TV (k : S.Keys D) (h : Free S.Clash D) {u Rs} (r : run (get D) ((S.plus Hs).TV u Rs) = some ()) :
    S.SettledH Hs D u := by
  simp only [TV, run_bind_some, run_test, plus_ver] at r
  obtain ⟨o, a, _, b, c⟩ := r
  obtain ⟨X, x1, x2⟩ := visit_raw c
  refine ⟨o, ⟨a, b⟩, X, fun l x => ?_, x1 _ List.mem_cons_self⟩
  obtain ⟨R, e, a, b, c⟩ := x2 l x
  obtain ⟨i, j1, j2, j3⟩ := c (List.mem_toFinset.2 (List.mem_map.2 ⟨_, get_mem e, rfl⟩))
  cases (Hashed.uniq (S := S) k h a j1).1
  exact ⟨R, a, b, j2, j3⟩
theorem SettledH.settled {u} (s : S.SettledH Hs D u) : S.Settled D u :=
  let ⟨o, a, X, c, x⟩ := s
  ⟨o, a, X, fun l m => let ⟨R, a, b, c, d⟩ := c l m; ⟨R, a, b, c, fun k n => d k (List.mem_append_left _ n)⟩, x⟩
theorem SettledH.step (Z : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u W} (s : S.SettledH Hs D u) (t : S.tab D u = some W) :
    (∃ z, S.Fine D u W z) ∧ (∀ c ∈ (S.frame u.id W).kids, S.SettledH Hs D c) ∧
      ∀ H ∈ Hs, ∀ l ∈ H.links u.id (S.Lam u.id W), (S.plus Hs).Seen (get D) l := by
  obtain ⟨o, a, b⟩ := s
  obtain ⟨R, ⟨v, r, g⟩, v0, p, n⟩ := seen_closed _ b
  obtain ⟨W', z, f, rfl, out, e, c⟩ := Sys.step Z k h a r g v0 p
  cases f.tab.symm.trans t
  exact ⟨⟨z, f⟩, fun x m => ⟨out x, (c x m).1, n _ (List.mem_append_left _ (e ▸ List.mem_map.2 ⟨x, m, rfl⟩))⟩,
    fun H m l x => n _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨H, m, x⟩))⟩
theorem SettledH.reach (Z : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u a} (s : S.SettledH Hs D u)
    (r : Relation.ReflTransGen (S.Child D) u a) : S.SettledH Hs D a := by
  induction r with
  | refl => exact s
  | tail _ x ih => obtain ⟨W, t, m⟩ := x; exact (ih.step Z k h t).2.1 _ m
theorem rcd_of (k : S.Keys D) (h : Free S.Clash D) {R g} (a : S.Hashed (get D) H.hid R g) : H.rcd S D g = some R := by
  obtain ⟨v, a, rfl⟩ := a
  have : S.find D (.rcd, S.dg v) = _ := (ask_has k (e := .rcd ..) a).find h
  simp [HSys.rcd, this]
theorem link_id {c t l} (h : l ∈ H.link c t) : l.id = H.hid := by
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
variable [Nonempty T.V]
theorem SettledH.got (Z : S.Sound) (ZH : H.Sound S) (m : H ∈ Hs) (k : S.Keys D) (h : Free (S.EvH Hs) D) {u W z}
    (s : S.SettledH Hs D u) (t : S.tab D u = some W) (o : S.one u = some z) {c} (hc : c ∈ H.hist u.id W) :
    (run (get (older D z)) (H.ver S c)).isSome ∧ ∃ w, H.Got S D c w := by
  obtain ⟨⟨z', f⟩, -, n⟩ := s.step Z k (EvH.ev h) t
  cases f.one.1.symm.trans o
  obtain ⟨x, -, va, -⟩ := f.valid
  have up := h.get_mono (older_suffix D z)
  obtain ⟨out, a, b⟩ := hist_run ZH (k.const h) up va fun q m => let ⟨v, a, b, _⟩ := f.gates q m; ⟨v, a, b⟩
  have y : ∀ l ∈ H.link c (out c), ∃ R ∈ H.rcd S D l.lam, l.v0 = S.ev R l.xi ∧ S.Opened (get D) H.hid R := fun l e => by
    obtain ⟨R, r1, r2, r3, -⟩ := seen_closed _ (n H m l (b ▸ List.mem_filterMap.2 ⟨c, hc, e⟩))
    rw [link_id e] at r1 r3
    exact ⟨R, rcd_of k (freeClash (EvH.ev h)) r1, r2, r3⟩
  obtain ⟨w, w1, w2, w3⟩ := HSys.readout ZH (EvH.h h m) (run_mono up (a c hc)) fun l e => let ⟨R, a, b, _⟩ := y l e; ⟨R, a, b⟩
  refine ⟨by rw [a c hc]; rfl, w, w1, w2, fun n => ?_⟩
  obtain ⟨l, l1, l2⟩ := w3 n
  obtain ⟨R, r1, -, r2⟩ := y l l1
  cases l2.symm.trans r1
  exact r2
/-- **The unfolding theorem with history formats, off the events.** -/
theorem alwaysH (Z : S.Sound) (ZH : ∀ H ∈ Hs, H.Sound S) (k : S.Keys D0) (h : Free (S.EvH Hs) E) {s}
    (hs : ∀ i, s ≤ S.len i + 1) : S.AlwaysH Hs s D0 E := fun D a b u Rs r => by
  have hD := h.suffix b
  have k := k.mono hD a
  have x := SettledH.of_TV k (freeClash (EvH.ev hD)) r
  refine ⟨x.settled.unfolds Z k (EvH.ev h) b hs, fun y r W t z o H m c hc => ?_⟩
  obtain ⟨g, w, e⟩ := (x.reach Z k (EvH.ev hD) r).got Z (ZH H m) m k hD t o hc
  exact ⟨g, w, e, fun D' i j => HSys.tab_fixed (ZH H m).toForm (HSys.freeClash (EvH.h (h.suffix j) m)) i e.1⟩
end LazyTwins.Sys
