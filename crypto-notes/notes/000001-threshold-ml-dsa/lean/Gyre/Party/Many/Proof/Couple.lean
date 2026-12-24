import Gyre.Party.Many.Proof.Mirror
import Gyre.Party.Bridge.Proof.Couple
/-! # From one move to the whole run -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book Public)
open Gyre.Records.Typed (In)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf digestOf digestBytes Sizes fixed_bind'' fixed_serve')
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {v : Locks p K}

/-- A member that has dealt holds the name of the batch of its typed process. -/
theorem Phased.dealt {O : Oracles} {x : Member} {wl t} (h : Phased gt H E O x wl t) (n : ∀ s, x.phase ≠ .hello s) : ∃ B, Dealt gt x wl t B := by
  unfold Phased at h
  split at h
  · exact (n _ ‹_›).elim
  · exact h.imp fun _ h => h.1
  · exact h.imp fun _ h => h.elim fun _ h => h.1
  · exact h.imp fun _ h => h.elim fun _ h => h.1
variable {x : Drawn.State p} {d : Desk p} {s : TState p κ K} {b : TBook p κ K}
/-- A clash on bytes is a twin among the typed processes. -/
theorem twin_of_clash {pub σ} (each : ∀ (n : ℕ), ∀ q ∈ x.procs[n]?, ∃ y, ∃ t ∈ s.procs[n]?, ProcMirror H E gt gp v pub σ q y t)
    (h : Drawn.Clash x) : Twin κ s := by
  obtain ⟨n, m, ne, q, hq, q', hq', me, a, a', sid⟩ := h
  obtain ⟨_, t, ht, P⟩ := each n q hq
  obtain ⟨_, t', ht', P'⟩ := each m q' hq'
  obtain ⟨B, u⟩ := (P.phased 0).dealt a
  obtain ⟨B', u'⟩ := (P'.phased 0).dealt a'
  exact ⟨n, m, ne, t, ht, t', ht', P.base.me.1.symm.trans (me.trans P'.base.me.1), B, u.batch, B', u'.batch,
    Bridge.digestBytes_inj.1 (u.sid.symm.trans (sid.trans u'.sid))⟩
theorem Mirror.twin {z} (m : Mirror H E Ends gt gp v z x d s b) (h : Drawn.Clash x) : Twin κ s :=
  twin_of_clash (fun n q hq => let ⟨y, _, t, ht, _, P⟩ := m.each n q hq; ⟨y, t, ht, P⟩) h
/-- Each typed process has its member on bytes. -/
theorem Mirror.back {z} (m : Mirror H E Ends gt gp v z x d s b) {t} (ht : t ∈ s.procs) :
    ∃ q ∈ x.procs, ∃ y, ProcMirror H E gt gp v z.public s.seeds q y t := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ht
  have lt : n < x.procs.length := m.procs.2 ▸ hn
  obtain ⟨y, -, t, ht, -, P⟩ := m.each n _ (List.getElem?_eq_getElem lt)
  cases (List.getElem?_eq_getElem hn).symm.trans ht
  exact ⟨_, List.getElem_mem lt, y, P⟩
variable (κ gt gp) in
/-- The place of a link key in the table of coins. -/
def linkAt (ek : Bytes) : Seed := fun k => ((seen κ gt gp).digest 9 ek).getD k.val 0
theorem names_key {pub σ q y t ek} (P : ProcMirror H E gt gp v pub σ q y t) (h : Records.Typed.Linking.Names t ek) :
    ∃ c ∈ q.named, ∃ i ∈ c.all, ek = c.linkKey i := by
  rcases h with ⟨l, hl, rfl⟩ | ⟨⟨a, n, ha⟩, l, hl, rfl⟩
  · exact ⟨_, .head _, _, P.base.who.mem.1 hl, P.base.who.keys hl⟩
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (P.base.target.2 (by
      rcases P.base.job with k | ⟨-, _, -, k⟩ | k
      exacts [absurd (ha.symm.trans k.2) nofun, absurd (ha.symm.trans k) nofun, k.1]))
    exact ⟨c, by simp [Proc.named, hc], _, (P.base.next c hc).mem.1 hl, (P.base.next c hc).keys hl⟩
/-- The links of related states can be read from the table of coins. -/
theorem Mirror.good {z} (m : Mirror H E Ends gt gp v z x d s b) (tw : d.twin = false) : Records.Typed.Linking.Good z.kem (linkAt κ gt gp) s b where
  slot t ht := let ⟨_, _, _, P⟩ := m.back ht; P.base.me.2.2.2 ▸ P.slot
  seeds a e he := ⟨(m.slots.keys a e he).1, (m.slots.keys a e he).2, m.shown a (List.getElem?_eq_some_iff.1 he).1⟩
  once a a' e he e' he' u u' := Fin.ext (m.slots.once _ _ e he e' he' u u')
  known t ht ek h a ha := by
    obtain ⟨q, hq, y, P⟩ := m.back ht
    obtain ⟨c, hc, i, hi, rfl⟩ := names_key P h
    exact (m.known q hq c hc a ha i hi).symm
  apart t ht t' ht' _ ek ek' h h' e := by
    obtain ⟨q, hq, y, P⟩ := m.back ht
    obtain ⟨q', hq', y', P'⟩ := m.back ht'
    obtain ⟨c, hc, i, hi, rfl⟩ := names_key P h
    obtain ⟨c', hc', i', hi', rfl⟩ := names_key P' h'
    refine (List.cons.inj (m.kept.2 tw _ ((m.filed.2 q hq).2 c hc i hi) _ ((m.filed.2 q' hq').2 c' hc' i' hi') ?_)).2
    refine List.ext_getElem (List.length_ofFn.trans List.length_ofFn.symm) fun k a a' => ?_
    have := congrFun e ⟨k, a.trans_eq List.length_ofFn⟩
    simpa only [linkAt, List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ a'] using this
  one t ht t' ht' e := by
    obtain ⟨q, hq, y, P⟩ := m.back ht
    obtain ⟨q', hq', y', P'⟩ := m.back ht'
    obtain ⟨-, -, -, e₁, e₂, e₃⟩ := purpose_inj P.base.who.formed P'.base.who.formed (List.cons.inj (m.kept.2 tw _ (m.filed.2 q hq).1.1 _
      (m.filed.2 q' hq').1.1 (P.base.name.2.1.trans ((congrArg digestBytes e).trans P'.base.name.2.1.symm)))).2
    rw [P.base.who.eq, P'.base.who.eq]
    show Records.Typed.seats (π := primitives p κ K) _ q.record.f q.record.T q.record.keys =
      Records.Typed.seats (π := primitives p κ K) _ q'.record.f q'.record.T q'.record.keys
    rw [e₁, e₂, e₃]

variable (H E Ends v) (dec : Decoder) (g : Table)
variable (κ) in
/-- The host of the game with drawn secrets. -/
def hostL (x : Move p) (s : Drawn.State p) : PMF (x.Reply × Drawn.State p) :=
  fixed (fun _ => ()) (Drawn.answer κ K v.ids g H E Ends dec wd v.toVault x s)
variable (κ) in
/-- A win of the game with drawn secrets, at its end. -/
def WinL (NG N : ℕ) (y : Bytes × Bytes × Sig) (s : Drawn.State p) : Prop :=
  Drawn.Clash s ∨ ∃ h ∈ s.disk.find? (·.held.sharing.name = y.1), Records.Typed.Accepts H E h.held.sharing.rho h.held.sharing.t y.2.1 y.2.2 ∧
    s.Open κ v.ids (Party.oracles κ g) (·.sharing) Drawn.log NG N h y.2.1
theorem drawn_law (NG N : ℕ) (𝒜 : Adversary p) :
    mean (Env.closed.law (Drawn.run κ H E Ends dec g v.ids v.toVault NG N 𝒜)) (fun r => Common.ind r) =
      mean (lawWith (hostL κ H E Ends v dec g) (𝒜 (keys κ v.ids)) ⟨[], [], [], [], [], []⟩) fun r => Common.ind (WinL κ H E v g NG N r.1 r.2) := by
  rw [Env.closed, Env.law_fixed]
  simp only [Drawn.run, fixed_bind'', mean_bind]
  rw [fixed_serve']
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨name, m, σ⟩, s⟩ := r
  dsimp only
  by_cases hc : Drawn.Clash s
  · rw [if_pos hc]
    show mean (PMF.pure True) _ = _
    rw [mean_pure]; exact congrArg Common.ind (propext ⟨fun _ => .inl hc, fun _ => trivial⟩)
  · rw [if_neg hc]
    rcases hf : List.find? (fun x => decide (x.held.sharing.name = name)) s.disk with _ | h
    · simp only [hf]
      show mean (PMF.pure False) _ = _
      rw [mean_pure]; exact congrArg Common.ind (propext ⟨False.elim, fun h => by
        rcases h with h | ⟨h', e, -⟩
        · exact hc h
        · exact absurd (hf.symm.trans e) (by simp)⟩)
    · obtain ⟨u, hv, hacc⟩ := Records.Typed.accepts_fixed H E h.held.sharing.rho h.held.sharing.t m σ
      simp only [hf]
      rw [fixed_bind'', hv, PMF.pure_bind]
      show mean (PMF.pure _) _ = _
      rw [mean_pure]
      refine congrArg Common.ind (propext ⟨fun h' => .inr ⟨h, hf, hacc.2 h'.1, h'.2⟩, fun h' => ?_⟩)
      rcases h' with h' | ⟨h'', e, a, b⟩
      · exact absurd h' hc
      · have := hf.symm.trans e; cases this; exact ⟨hacc.1 a, b⟩
/-- On fixed tables and secrets, the game with drawn secrets wins no more often than the run on the table of coins is worth, or a move names a link
key early. -/
def CouplesD : Prop := ∀ (p : Setup) κ K H E Ends dec (𝒜 : Adversary p) (NG N : ℕ) (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) v z,
  Coded wd p → Sizes κ → Decoder.Good dec → Rooted gt gp v z →
  mean (Env.closed.law (Drawn.run κ H E Ends dec (glued κ wd gt gp) v.ids v.toVault NG N 𝒜)) (fun r => Common.ind r) ≤
    tabWorth κ H E Ends gt gp z (linkAt κ gt gp) (fun y s => Records.Typed.Won H E NG N (digestOf y.1, y.2) s) 𝒜 +
      hit (hostL κ H E Ends v dec (glued κ wd gt gp)) (fun x s => ∃ a, Early κ v.kem a x s) (𝒜 (keys κ v.ids)) ⟨[], [], [], [], [], []⟩
variable {H E Ends dec} in
/-- A move that couples without the mark couples with it. -/
theorem MoveMirrors.marks {mv : Move p} (h : MoveMirrors κ K H E Ends dec mv) : MoveMarks κ K H E Ends dec mv := fun gt gp v z x d s m b r k e tw nt => by
  have c := h gt gp v z x d s b r k e tw nt
  rw [rightMove, ← Records.Typed.Givers.serve_same _ (s, m), lawWith_map, ← PMF.map_id (Env.closed.law _)] at c
  exact c.of_map.mono (fun _ _ => .imp_left (.imp_right .inl)) le_rfl le_rfl
/-- From one move to the whole run. -/
theorem couples_of (hM : ∀ (p : Setup) κ K H E Ends dec mv, Coded wd p → Sizes κ → Decoder.Good dec → MoveMarks (p := p) κ K H E Ends dec mv)
    (hS : Starts) (hW : Wins) : CouplesD := by
  intro p κ K H E Ends dec 𝒜 NG N gt gp v z hc hk hd r
  have ks : keys κ v.ids = fun j => if j ∈ p.C then [] else z.public j := funext fun j => by rw [← r.publics]; rfl
  rw [drawn_law, ks]
  refine le_worth (Inv := fun s u => Mirror H E Ends gt gp v z.toSeeds s u.1 u.2.1.1 u.2.2)
    (fun x s u m live go => ?_) (fun a s u w m => ?_) _ (hS p κ K H E Ends gt gp v _)
  · have tw : u.1.twin = false := by simpa using fun e => go (.inl e)
    refine ⟨m.good tw, ?_⟩
    have c := hM p κ K H E Ends dec x hc hk hd gt gp v z s u.1 u.2.1.1 u.2.1.2 u.2.2 r m live tw fun e => go (.inr (.inl e))
    rw [Env.closed, Env.law_fixed] at c
    intro F F' top hF
    rw [hostR, mean_map]
    exact c F (fun r => F' (r.1.1.1, r.1.1.2, r.1.2, r.2)) top fun l r h => hF _ _ h
  · rcases hW p κ K H E Ends gt gp v z s u.1 u.2.1.1 u.2.2 NG N a r m w with h | h | h
    exacts [.inr h, .inl (.inr (.inl h)), .inl (.inl h)]
end Gyre.Party.Many
