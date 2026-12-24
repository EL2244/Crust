import MoulinTables.Proof.Two.Engine.Touch.Law

/-! # New streams under a new name keep the relation -/
noncomputable section
namespace MoulinTables.Two.Run.Touch
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {g : (z : Z F C C') → ZV F C C' z}
variable {f f' : (F.setting C C').Func} {rid : F.Dg} {ρ : F.Dg → Option F.Rounds} {h h' : F.Sources × F.Values} {υ : F.Rounds} {s : Pair}

theorem streams_off {rid' : F.Dg} (P) (e : rid' ≠ rid) : (renew f rid h υ).streams P rid' = f.streams P rid' := by
  rcases hk : f.known with _ | k <;> simp only [Func.streams, renew, hk, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
    update_of_ne e]
theorem streams_at (P) (hk : f.known.isSome) {k : F.Streams} (e : ∀ U, U ≠ C' → f.streams P rid U = k U) :
    (renew f rid h υ).streams P rid = Setting.pick (G := F.setting C C') h (withRounds k υ) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hk
  funext U
  simp only [Func.streams, renew, hn, Option.map_some, Option.getD_some, update_self, Setting.pick]
  split_ifs with u
  · rfl
  · have := e U u
    simp only [Func.streams, hn, Option.getD_some, Setting.pick, if_neg u] at this
    simp only [withRounds, this]
theorem under_eq (X : F.Rules C C') : ∃ P, ∀ (f : (F.setting C C').Func) rid, under f rid = f.streams P rid :=
  have h : Nonempty (F.setting C C').Program := let o : F.Order := ⟨0, 0, fun _ => Classical.arbitrary _⟩; ⟨o.program (X.layout o)⟩
  ⟨h.some, fun _ _ => dif_pos h⟩
theorem under_off {rid' : F.Dg} (e : rid' ≠ rid) : under (renew f rid h υ) rid' = under f rid' := by
  simp only [Frame.under, streams_off _ e]
  simp only [renew, update_of_ne e]
theorem under_at (X : F.Rules C C') (hk : f.known.isSome) {k : F.Streams} (e : ∀ U, U ≠ C' → under f rid U = k U) :
    under (renew f rid h υ) rid = Setting.pick (G := F.setting C C') h (withRounds k υ) := by
  obtain ⟨P, hP⟩ := under_eq X
  rw [hP] at e ⊢
  exact streams_at P hk e
theorem off (new : ρ rid = none) {rid' : F.Dg} (t : (ρ rid').isSome) : rid' ≠ rid := fun e => by simp [e, new] at t
theorem more {rid' : F.Dg} (t : (ρ rid').isSome) : (update ρ rid (some υ) rid').isSome := by
  by_cases e : rid' = rid
  · simp [e]
  · rwa [update_of_ne e]
theorem cases_new {rid' : F.Dg} (t : (update ρ rid (some υ) rid').isSome) : rid' = rid ∨ rid' ≠ rid ∧ (ρ rid').isSome := by
  by_cases e : rid' = rid
  · exact .inl e
  · exact .inr ⟨e, by rwa [update_of_ne e] at t⟩

theorem sound_renew (S : Sound X s f ρ) (new : ρ rid = none) (hk : f.known.isSome) : Sound X s (renew f rid h υ) (update ρ rid (some υ)) :=
  have hk' : (renew f rid h υ).known.isSome := by simpa [renew] using hk
  { S with
    touched := fun _ _ => hk'
    even := fun P r => by
      by_cases e : r = rid
      · rw [e, under_at X hk fun _ _ => rfl, streams_at P hk fun U _ => congrFun (S.even P rid) U]
      · rw [streams_off P e, under_off e, S.even]
    salt := fun j a => ⟨(S.salt j a).1, hk', (S.salt j a).2.2⟩
    request := fun r B e => ⟨more (S.request r B e).1, (S.request r B e).2⟩
    passed := fun j m out e => by
      obtain ⟨r, B, y, got, a, b⟩ := S.passed j m out e
      exact ⟨r, B, y, got, a, by rwa [streams_off _ (off new (S.request r B a).1)]⟩ }
theorem twin_renew (T : Twin s f f' ρ) (L : Link C' (under (renew f rid h υ) rid) s (under (renew f' rid h' υ) rid)) :
    Twin s (renew f rid h υ) (renew f' rid h' υ) (update ρ rid (some υ)) :=
  { T with
    known := by simp only [renew, T.known]
    link := fun r t => (cases_new t).elim (fun e => e ▸ L) fun e => by rw [under_off e.1, under_off e.1]; exact T.link r e.2 }
theorem runs_renew {m : F.Home} (S : Sound X s f ρ) (R : Runs m f) (new : ρ rid = none) : Runs m (renew f rid h υ) :=
  { R with
    fixed := R.fixed.trans (by simp [renew])
    runs := fun j n r o e => by
      obtain ⟨a, b, B, c, d⟩ := R.runs j n r o e
      exact ⟨a, b, B, c, by rwa [streams_off _ (off new (S.request r B c).1)]⟩ }

theorem under_name {y : Item} {rid' : F.Dg} {a a' : F.Index} (u : Under' y rid a) (u' : Under' y rid' a') : rid = rid' := by
  rcases u with rfl | rfl <;> rcases u' with e | e <;> first | exact (name_inj (by injection e)).1 | cases e
variable {key : Key} {W : Desk F.R} {V : Vault p} {w : F.Index → Attempt p.row p.seeds} {t : F.Index → Toss}
theorem fresh (S : Secrets g key f ρ W V) (new : ρ rid = none) : ∀ y ∈ batch rid, y ∉ W.book.made := fun y ⟨_, u⟩ m => by
  obtain ⟨r, a, tr, u'⟩ := (S.made y).1 m
  exact off new tr (under_name u' u)
theorem secrets_renew (S : Secrets g key f ρ W V) (L : ∀ a, let u := under (renew f rid h υ) rid
      w a = attemptOf C' u key.2 a ∧ F.R.enc (t a) = tossOf u a ∧
      Keyed C' u a (g (.inr (.coinKeys (F.name rid a)))) (g (.inr (.keys (F.name rid a)))) (g (.inr (.deltas (batchOf rid))))) :
    Secrets g key (renew f rid h υ) (update ρ rid (some υ)) (adds W (batch rid)) (fill V rid w t) where
  made y := by
    refine ⟨fun m => Or.elim m (fun ⟨a, u⟩ => ⟨rid, a, by simp, u⟩) fun m => ?_, fun ⟨r, a, tr, u⟩ => ?_⟩
    · obtain ⟨r, a, tr, u⟩ := (S.made y).1 m; exact ⟨r, a, more tr, u⟩
    · exact (cases_new tr).elim (fun e => .inl ⟨a, e ▸ u⟩) fun e => .inr ((S.made y).2 ⟨r, a, e.2, u⟩)
  values r a tr := by
    rcases cases_new tr with rfl | ⟨e, tr⟩
    · simpa only [fill, setAt_at (name_one r)] using L a
    · have o (b) : F.name r a ≠ F.name rid b := fun e' => e (name_inj e').1
      simpa only [fill, setAt_off _ _ o, under_off e] using S.values r a tr
theorem matches_fill {m : Mine F.R} {j : p.Party} {x : Named F.R} {y : Item} (o : y ∉ batch rid) (M : Matches g m j x V y) :
    Matches g m j x (fill V rid w t) y := by
  rcases y with a | a | a
  · simpa only [Matches, fill, setAt_off (m := a) _ _ fun b e => o ⟨b, .inl (congrArg _ e)⟩] using M
  · exact M
  · simpa only [Matches, fill, setAt_off (m := a) _ _ fun b e => o ⟨b, .inr (congrArg _ e)⟩] using M
theorem desks_renew {m : F.Home} {c : F.Copy C C'} (D : Desks g key m f c W V) (So : Sound X s f ρ) (S : Secrets g key f ρ W V) (new : ρ rid = none) (σ) :
    Desks g key m (renew f rid h υ) { c with rounds := σ, func := renew c.func rid h' υ } (adds W (batch rid)) (fill V rid w t) :=
  { D with
    book := by rw [adds, D.book]
    named := fun y x e => by
      obtain ⟨r, a, B, d, z, σ', u, b, q', q⟩ := D.named y x e
      exact ⟨r, a, B, d, z, σ', u, b, q', by rwa [under_off (off new (So.request r B b).1)]⟩
    held := fun j y e => by
      obtain ⟨a, b, c, d, x, q, M⟩ := D.held j y e
      exact ⟨a, b, c, .inr d, x, q, matches_fill (fun u => fresh S new y u d) M⟩ }

variable (N : ℕ)
/-- The first appearance of a name, for a state that differs from a related one in a part that the draw does not read. -/
theorem touch_agree (law : LawTouch) (ok : F.Ok) {l : Left F C C'} {r : Right F C C'} (R : Rel X g key l r) (hk : l.2.1.known.isSome)
    (kk : l.1.desk.book.key ≠ none) (rid : F.Dg) (m' : F.Home) (ψ ψ' : (F.setting C C').Func → (F.setting C C').Func) (ru)
    (st : ∀ f, under (ψ f) rid = under f rid) (st' : ∀ f, under (ψ' f) rid = under f rid)
    (cm : ∀ h υ, renew (ψ l.2.1) rid h υ = ψ (renew l.2.1 rid h υ)) (cm' : ∀ h υ, renew (ψ' r.1.func) rid h υ = ψ' (renew r.1.func rid h υ)) :
    Coupled (fun a b => ∃ l' r', Rel X g key l' r' ∧ (l'.2.2 rid).isSome ∧ l'.1 = l.1 ∧ l'.2.1 = { l.2.1 with hid := l'.2.1.hid, known := l'.2.1.known } ∧
        r'.1.func = { r.1.func with hid := r'.1.func.hid, known := r'.1.func.known } ∧
        a = (m', ψ l'.2.1, l'.2.2) ∧ b = ({ r'.1 with func := ψ' r'.1.func, runs := ru }, r'.2)) 1 0
      (fixed g (touchL (m', ψ l.2.1, l.2.2) rid))
      (fixed g (serveWire N key (Copy.touch { r.1 with func := ψ' r.1.func, runs := ru } rid) r.2)) := by
  obtain ⟨m, f, ρ⟩ := l
  obtain ⟨c, W, V⟩ := r
  have hρ : c.rounds = ρ := R.rounds
  by_cases new : ρ rid = none
  · rw [touchL_law g _ rid new, touchR_law N g key { c with func := ψ' c.func, runs := ru } rid W V (by rw [← hρ] at new; exact new) (by rw [R.desks.book]; exact kk) (fresh R.secrets new)]
    have e (U) (u : U ≠ C') : under c.func rid U = under f rid U := by
      obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.1 hk
      have a : f.known = some k := hk'
      have b : c.func.known = some k := R.twin.known.symm.trans a
      obtain ⟨P, hP⟩ := under_eq X
      simp only [hP, Func.streams, Setting.pick, a, b, Option.getD_some, plus_eq, if_neg u]
    have sp {β : Type} [Zero β] (q : F.Sources → β) : (spread (C' := C') fun U => q (under c.func rid U).1) = spread (C' := C') fun U => q (under f rid U).1 := by
      funext i; simp only [spread]; split_ifs; exacts [by rw [e _ (Subtype.property (p := (· ≠ C')) _)], rfl]
    have co (w h u) : copied C' (under c.func rid) w h u = copied C' (under f rid) w h u := by
      have a (υ : F.Rounds) : (fun U => if U = C' then h else withRounds (under c.func rid) υ U) =
          fun U => if U = C' then h else withRounds (under f rid) υ U := funext fun U => by
        split_ifs with u; exacts [rfl, by simp only [withRounds, e U u]]
      have b (a) : ∑ U with U ≠ C', ((under c.func rid U).1.piece a).1 = ∑ U with U ≠ C', ((under f rid U).1.piece a).1 :=
        sum_congr rfl fun U u => by rw [e U (mem_filter.1 u).2]
      have b' (a) : ∑ U with U ≠ C', ((under c.func rid U).1.piece a).2.1 = ∑ U with U ≠ C', ((under f rid U).1.piece a).2.1 :=
        sum_congr rfl fun U u => by rw [e U (mem_filter.1 u).2]
      simp only [copied, a, b, b']
    have spp (a : F.Index) := sp (·.piece a)
    simp only [st, st', spp, co]
    have L₀ := law p F C C' key.2 (under f rid) (fun a => g (.inr (.coinKeys (F.name rid a)))) (fun a => g (.inr (.keys (F.name rid a))))
      (g (.inr (.deltas (batchOf rid)))) ok
    dsimp only at L₀
    refine Coupled.map (Coupled.mono L₀ (fun a b q => ?_) le_rfl le_rfl)
    obtain ⟨e₁, L, vals⟩ := q
    have s₁ := under_at X (h := keyed C' (under f rid) (fun a => g (.inr (.coinKeys (F.name rid a)))) (fun a => g (.inr (.keys (F.name rid a))))
      (g (.inr (.deltas (batchOf rid)))) a.1) (υ := a.2) (rid := rid) hk fun _ _ => rfl
    have hk' : c.func.known.isSome := R.twin.known ▸ hk
    have s₂ := under_at X (h := (copied C' (under f rid) b.1 b.2.2.1 b.2.2.2).2) (υ := a.2) (rid := rid) hk' e
    rw [e₁] at L ⊢
    refine ⟨(m, renew f rid _ a.2, update ρ rid (some a.2)), ({ c with rounds := update ρ rid (some a.2), func := renew c.func rid _ a.2 },
      adds W (batch rid), fill V rid b.1 b.2.1), ⟨rfl, R.salts, R.runs, sound_renew R.sound new hk, sound_renew R.copy new hk',
      twin_renew R.twin (by rw [s₁, s₂]; exact L), runs_renew R.sound R.noted new, secrets_renew R.secrets (by rw [s₁]; exact vals),
      desks_renew R.desks R.sound R.secrets new _⟩, by simp, rfl, rfl, rfl, by rw [cm], by rw [cm', hρ]⟩
  · have t : (ρ rid).isSome := Option.isSome_iff_ne_none.2 new
    rw [touchL, if_pos t, Copy.touch, if_pos (by rw [← hρ] at t; exact t)]
    exact Coupled.pure ⟨_, _, R, t, rfl, rfl, rfl, rfl, rfl⟩

end MoulinTables.Two.Run.Touch
