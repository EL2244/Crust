import MoulinCores.Witness.Engine.Signs.World

/-! # An honest batch on strings, at any point of a game -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof SeedEngine.Proof.Game
  SeedEngine.Proof.Honest
open SeedEngine.Specified (Intake)
open SeedEngine.Specified.Witness (Acts Wraps taken gotTo said_of asides_eq put_put full mem_full)
open SeedEngine.Keyed.Proof (IsFix)
namespace Posting
variable {G : Setting} [G.Chosen] {X : G.Profile} {I : Intake G} {N : G.Matching} {p : G.Plan} {wrap : G.H → ℕ → G.Msg → G.Str}
  {hid : G.Table} {ν : G.H → G.Dg} {v : G.View} {a : G.Replies} {o : G.H → G.Sent} {σ : Type} {n : ℕ} {y : G.Entry}
  {H : (c : G.Call) → σ → PMF (Call.Ans G c × σ)} {abs : σ → G.Real} {J : σ → Prop} {g : (z : G.Hash) → Hash.Ans G z} {s s₀ : σ}

variable (abs J s₀) in
/-- The host keeps its invariant, and streams, store and counts stand. -/
def Stands (s : σ) : Prop := J s ∧ Post.Same (abs s₀) (abs s)
/-- The run number `n` of a party, with its mark of Join. -/
def spot (n : ℕ) (x : G.Real) (j : G.H) : G.Run × Option (G.Program × G.Dg) := (x.runs j n, x.joined j n)

omit [G.Chosen] in
theorem all_support {β : Type} {z : β} (f : G.H → Prog G.Call (Call.Ans G) β) (A : G.H → G.Run × Option (G.Program × G.Dg) → Prop)
    (B : G.H → β → G.Run × Option (G.Program × G.Dg) → Prop)
    (step : ∀ j ∈ p.prog.targets, ∀ s, Stands abs J s₀ s → A j (spot n (abs s) j) → ∀ r ∈ (lawWith H (f j) s).support,
      Stands abs J s₀ r.2 ∧ B j r.1 (spot n (abs r.2) j) ∧ ∀ l ≠ j, spot n (abs r.2) l = spot n (abs s) l)
    (hs : Stands abs J s₀ s) (hA : ∀ j ∈ p.prog.targets, A j (spot n (abs s) j)) : ∀ r ∈ (lawWith H (Post.toAll p.prog z f) s).support,
      Stands abs J s₀ r.2 ∧ ∀ j, (j ∈ p.prog.targets → B j (r.1 j) (spot n (abs r.2) j)) ∧ (j ∉ p.prog.targets → r.1 j = z) :=
  inTurn_support _ (Stands abs J s₀) (fun j s => j ∈ p.prog.targets → A j (spot n (abs s) j))
    (fun j b s => (j ∈ p.prog.targets → B j b (spot n (abs s) j)) ∧ (j ∉ p.prog.targets → b = z)) (fun j s hs ha r hr => by
      split_ifs at hr with hj
      · obtain ⟨g, b, k⟩ := step j hj s hs (ha hj) r hr
        exact ⟨g, ⟨fun _ => b, fun c => absurd hj c⟩, fun l ne => by rw [k l ne]; exact ⟨id, fun _ => id⟩⟩
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨hs, ⟨fun c => absurd c hj, fun _ => rfl⟩, fun _ _ => ⟨id, fun _ => id⟩⟩) hs hA

variable (p ν v a) in
/-- The run holds the view, the message and the private replies so far. -/
def Holding (j : G.H) (m : G.Sent) (l : G.Run × Option (G.Program × G.Dg)) : Prop :=
  (∃ u, l.1 = .live { p.live ν j v with sent := u, got := gotTo p a j v.len } ∧ (v.len < p.prog.last → u = m.msg)) ∧ l.2 = some (p.prog, v.rid)
variable (X p hid ν v a o g n) in
/-- All targets have sent on the view. -/
def AllSent (x : G.Real) : Prop := ∀ j, Said X p hid ν v a (full g) j (o j) ∧ (j ∈ p.prog.targets → Holding p ν v a j (o j) (spot n x j))
theorem AllSent.coins {x : G.Real} (h : AllSent X p hid ν v a o n g x) (lt : v.len < p.prog.last) : ∃ z : G.H → ℕ → G.K.Λ,
    (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) ∧
    ∀ j ∈ p.prog.targets, v.len + 1 = p.prog.tied + 4 → j ∈ p.prog.dealers →
      ∃ d, Grown (full g) v.now j ((o j).msg.part j) (parts (p.prog.layers j)) d (z j) :=
  Ready.coins (s := ({ x with runs := fun j _ => .live { p.live ν j v with sent := (o j).msg } }, full g))
    (fun j => ⟨(h j).1, fun _ => ⟨_, rfl, fun _ => rfl⟩⟩) lt
omit [G.Chosen] in
theorem program_live {x : G.Real} {j : G.H} {L : G.Live} (h : x.runs j n = .live L) (hL : L.req.prog = p.prog) :
    (∀ e y Q, (Call.reply j n e y).program X x = some Q → Q = p.prog) ∧ ∀ y Q, (Call.verdict j n y).program X x = some Q → Q = p.prog := by
  constructor <;> intros <;> rename_i e <;> simp only [Call.program, h, hL] at e <;> exact (Option.some.inj e).symm
theorem taken_reply (hw : Wraps p wrap I) {j : G.H} (hj : p.Honest j) (lt : v.len < p.prog.last)
    (wr : p.Writes (v.len + 1) (p.prog.keep (v.len + 1) (sums p v a o)))
    (own : ∀ x, p.prog.when x = v.len + 1 → p.prog.owner x = some j → p.prog.keep (v.len + 1) (sums p v a o) x = (o j).msg x)
    {x : G.Real} (h : x.runs j n = .live { p.live ν j v with sent := (o j).msg, got := gotTo p a j v.len }) (y : G.Entry) :
    taken X I (.reply j n (wrap j (v.len + 1) (sums p v a o)) y) x =
      engine X (.reply j n (p.write (v.len + 1) (p.prog.keep (v.len + 1) (sums p v a o))) y) { x with runs := put x.runs j n (.live
        { p.live ν j v with sent := (o j).msg, got := gotTo p (more p v a o) j (v.len + 1) }) } := by
  obtain ⟨fill, nd, mem⟩ := hw j _ _ hj (Nat.le_add_left ..) lt wr
  obtain ⟨γ, g₁, g₂, e⟩ := asides_eq (X := X) _ h nd fun y hy =>
    ⟨((mem y).1 hy).2.1, if_neg fun c => by have := ((mem y).1 hy).1; have := c.2; omega⟩
  have eγ : γ = gotTo p (more p v a o) j (v.len + 1) := funext fun z => by
    by_cases c : p.prog.round z = v.len + 1 ∧ p.prog.target z = some j
    · rw [g₁ ⟨z, sums p v a o (.prog z)⟩ ((mem _).2 ⟨c.1, c.2, rfl⟩), gotTo, if_pos ⟨c.2, c.1.le⟩]
      simp only [Proof.Honest.more, if_pos c.1]
    · rw [g₂ z fun k => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 k
        exact c ⟨((mem y).1 hy).1, ((mem y).1 hy).2.1⟩]
      show gotTo p a j v.len z = _
      unfold gotTo
      by_cases k : p.prog.target z = some j
      · have ne : p.prog.round z ≠ v.len + 1 := fun e => c ⟨e, k⟩
        simp only [Proof.Honest.more, if_neg ne, k, true_and, show p.prog.round z ≤ v.len + 1 ↔ p.prog.round z ≤ v.len by omega]
      · simp only [k, false_and, if_false]
  simp only [taken, h]
  rw [show (p.live ν j v).req.prog = p.prog from rfl, show (p.live ν j v).view = v from rfl, e, pure_bind, fill _ own, eγ]
  rfl

variable (clean : G.corrupt = ∅) (tb : (abs s₀).table p.prog = hid.mix p.known) (ent : ∀ rid a j k, entryAt p hid rid a j k = y)
omit clean ent in
include tb in
theorem Stands.table (hs : Stands abs J s₀ s) : (abs s).table p.prog = hid.mix p.known := hs.2.table tb
include clean tb ent in
theorem sends (f : G.H → Prog G.Call (Call.Ans G) G.Sent) (A : G.H → G.Run × Option (G.Program × G.Dg) → Prop)
    (step : ∀ j ∈ p.prog.targets, ∀ s, Stands abs J s₀ s → A j (spot n (abs s) j) → ∀ r ∈ (lawWith H (f j) s).support,
      J r.2 ∧ ∃ u jn x, (x, full g) ∈ (lawWith (orc G) (Live.send X { p.live ν j v with sent := u, got := gotTo p a j v.len }
        ((abs s).table p.prog) j y) (full g)).support ∧ r.1 = x.1 ∧ abs r.2 = { abs s with runs := put (abs s).runs j n (.live x.2), joined := jn } ∧
        jn j n = some (p.prog, v.rid) ∧ ∀ l ≠ j, jn l = (abs s).joined l)
    (hs : Stands abs J s₀ s) (hA : ∀ j ∈ p.prog.targets, A j (spot n (abs s) j)) :
    ∀ r ∈ (lawWith H (Post.toAll p.prog .stop f) s).support, Stands abs J s₀ r.2 ∧ AllSent X p hid ν v a r.1 n g (abs r.2) := fun r hr => by
  obtain ⟨k, b⟩ := all_support f A (fun j b l => Said X p hid ν v a (full g) j b ∧ Holding p ν v a j b l) (fun j hj s hs ha r hr => by
    obtain ⟨i, u, jn, x, hx, e₁, e₂, j₁, j₂⟩ := step j hj s hs ha r hr
    rw [hs.table tb, ← Post.tab_all clean j, ← ent v.rid a j (v.len + 1)] at hx
    obtain ⟨sd, u', kp, eu⟩ := said_of hj u _ hx
    refine ⟨⟨i, by rw [e₂]; exact hs.2⟩, ⟨e₁ ▸ sd, ⟨u', ?_, e₁ ▸ eu⟩, by rw [e₂]; exact j₁⟩, fun l ne => ?_⟩
    · simp only [e₂, spot, put_self, kp]
    · simp only [e₂, spot, put_ne _ ne, j₂ l ne]) hs hA r hr
  refine ⟨k, fun j => ?_⟩
  by_cases hj : j ∈ p.prog.targets
  exacts [⟨((b j).1 hj).1, fun _ => ((b j).1 hj).2⟩, ⟨by rw [Said, if_neg hj]; exact (b j).2 hj, fun c => absurd c hj⟩]

variable (A : Acts X I H abs J p.prog g) (hw : Wraps p wrap I) (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) {rid : G.Dg}
  (no : ∀ a, ¬ p.Refused ((hid.mix p.known).src rid) a) {Z : ℕ → G.Dg → G.Replies → Prop}
  (off : ∀ r d e a, Z r d a → ¬ Hits p.prog (r + 1) (p.prog.coins (r + 1) (g (.chain (r + 1) d e)).2))
  (keep : ∀ v a o (z : G.H → ℕ → G.K.Λ) e, v.rid = rid → (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) →
    Z v.len v.now a → Z (v.len + 1) (g (.chain (v.len + 1) v.now e)).1 (more p v a o))
include clean tb ent A hw ok hP fits no off keep
theorem rounds_on (k : ℕ) (e : v.len + k = p.prog.last) (ep : v.rid = rid) (ha : Along p hid v a) (hz : Z v.len v.now a) (hs : Stands abs J s₀ s)
    (rd : AllSent X p hid ν v a o n g (abs s)) : ∀ r ∈ (lawWith H (rounds p.prog p.gather p.write wrap n y k v.len v.now o a) s).support,
      Stands abs J s₀ r.2 ∧ ∃ v', v'.len = p.prog.last ∧ v'.rid = rid ∧ v'.now = r.1.1 ∧ Along p hid v' r.1.2.1 ∧ Z v'.len v'.now r.1.2.1 ∧
        AllSent X p hid ν v' r.1.2.1 r.1.2.2 n g (abs r.2) := by
  induction k generalizing v o a s with
  | zero => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨hs, v, e, ep, rfl, ha, hz, rd⟩
  | succ k ih =>
    intro r hr
    have sh := hP.shape
    have lt : v.len < p.prog.last := by omega
    obtain ⟨z, hm', tz⟩ := rd.coins lt
    set m := p.prog.keep (v.len + 1) (sums p v a o) with hm
    have wr : p.Writes (v.len + 1) m := ⟨keep_keep .., _, _, follows_step ok sh fits ha hm', keep_more sh⟩
    set b := g (.chain (v.len + 1) v.now (p.write (v.len + 1) m)) with hb
    have adv (j : G.H) : lawWith (orc G) (advance call X p.prog j v (o j).msg (p.write (v.len + 1) m)) (full g) =
        lawWith (orc G) (tail p.prog p.lead v m b) (full g) := by
      rw [advance_eq (fits.read _ _ (Nat.le_add_left ..) lt wr) (keep_keep ..) fun x a b => lists_stand sh hm' a b, lawWith_call_seq,
        show orc G _ _ = _ from ro_some _ rfl, PMF.pure_bind, tail_eq (off _ _ _ _ hz) j p.lead]
    obtain ⟨t, ht⟩ := (fixed g (tail p.prog p.lead v m b)).support_nonempty
    have ht' := mem_full.2 ⟨ht, rfl⟩
    obtain ⟨-, ex, z', tz', ey⟩ := tail_support _ _ _ _ _ _ ht'
    rw [if_neg (not_or.2 ⟨fun ⟨le, bad⟩ => no _ (.inl ⟨v.len + 1, by omega, le, ep ▸ follows_step ok sh fits ha hm',
      by rwa [← replies_step sh ha (p.prog.coins (v.len + 1) b.2) ex z' b.1]⟩), fun c => off _ _ _ _ hz c.2⟩)] at ey
    set v' : G.View := ⟨v.rid, v.steps ++ [(⟨m, p.prog.coins (v.len + 1) b.2, ex, z'⟩, b.1)]⟩ with hv'
    have len : v'.len = v.len + 1 := len_snoc ..
    have now : v'.now = b.1 := by simp [hv', View.now]
    have one := replay (tail_noDraw _ _ _ _ _) ht' (.refl _)
    dsimp only at ey one
    rw [ey] at one
    rw [rounds] at hr
    obtain ⟨r₀, h₀, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨i₀, h₀⟩ := A.call hs.1 (fun ⟨_, e⟩ => nomatch e) (fun _ e => by cases e) h₀
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 (mem_full.1 h₀).1)
    have hs₁ : Stands abs J s₀ r₀.2 := ⟨i₀, e₂ ▸ hs.2⟩
    obtain ⟨r₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨g', rd'⟩ := sends (v := v') (a := more p v a o) (g := g) clean tb ent _ (fun j l => Holding p ν v a j (o j) l)
      (fun j hj s' hs' ⟨⟨u, hu, eu⟩, jn⟩ r hr => by
        have hu' : (abs s').runs j n = .live { p.live ν j v with sent := (o j).msg, got := gotTo p a j v.len } := eu lt ▸ hu
        obtain ⟨i, hx⟩ := A.call hs'.1 (fun ⟨_, e⟩ => nomatch e) ((program_live hu' rfl).1 _ _) hr
        erw [taken_reply hw ⟨hj, by simp [clean]⟩ lt wr (fun x a b => lists_stand sh hm' a b) hu'] at hx
        simp only [engine, put_self] at hx
        rw [if_pos (show (p.live ν j v).view.len < (p.live ν j v).req.prog.last from lt)] at hx
        obtain ⟨x1, h1, hx⟩ := mem_lawWith_seq.1 hx
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 ((adv j).trans one ▸ h1)
        obtain ⟨x2, h2, hx⟩ := mem_lawWith_seq.1 hx
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj (mem_lawWith_pure.1 hx)
        obtain ⟨e₁, e₃⟩ := Prod.mk.inj e₁
        refine ⟨i, (o j).msg, (abs s').joined, x2.1, ?_, e₁, by rw [e₃, put_put], jn, fun _ _ => rfl⟩
        rw [len]
        rw [show x2 = (x2.1, full g) from Prod.ext rfl e₂.symm] at h2
        exact h2) hs₁ (fun j hj => e₂ ▸ (rd j).2 hj) r₁ h₁
    refine ih (v := v') (by omega) ep (along_step ok sh fits ha hm' _ _ (fun e4 j hj => ?_) _) (by rw [len, now]; exact keep v a o z _ ep hm' hz)
      g' rd' r (by rw [len, now]; rw [e₁] at hr; exact hr)
    have ht := sh.preparers.1 (sh.dealers j hj).1
    obtain ⟨d, w⟩ := tz j ht e4 hj
    obtain ⟨d', w'⟩ := tz' e4 j hj
    refine (w'.unique w fun i hi => ?_).2
    unfold Msg.part
    split_ifs with hd
    · exact lists_stand sh hm' (by simp only [Program.when, hj, hi, and_self, if_true, e4]) rfl
    · rfl
end Posting
open Posting

theorem posts : Posts := by
  intro G _ X I N p wrap hid ν g σ H abs J s₀ n y rid mac Z clean ok hP fits hw A hJ tb ent no off keep z₀ hm hj r hr
  obtain ⟨r₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g₁, rd⟩ := sends (v := ⟨rid, []⟩) (a := 0) (g := g) (ν := ν) (X := X) (n := n) clean tb ent _ (fun j l => l.1 = .joining (p.live ν j ⟨rid, []⟩))
    (fun w hw s hs (hu : (abs s).runs w n = _) r hr => by
      obtain ⟨i, hx⟩ := A.call hs.1 (fun ⟨_, e⟩ => nomatch e)
        (fun Q e => by simp only [Call.program, hu] at e; exact (Option.some.inj e).symm) hr
      simp only [taken, engine, hu] at hx
      rw [if_pos (by
        refine sum_congr rfl fun j hj => ?_
        rw [hm j (mem_of_mem_erase hj) w hw (ne_of_mem_erase hj).symm, ← hs.table tb]; rfl)] at hx
      obtain ⟨x1, h1, hx⟩ := mem_lawWith_seq.1 hx
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (mem_lawWith_pure.1 hx)
      obtain ⟨e₁, e₃⟩ := Prod.mk.inj e₁
      refine ⟨i, 0, _, x1.1, ?_, e₁, e₃, put_self .., fun l ne => put_ne _ ne ..⟩
      have z : gotTo p (0 : G.Replies) w (View.len (⟨rid, []⟩ : G.View)) = fun _ => none := funext fun y => if_neg fun c => by
        have := idle_of_zero hP.shape (Nat.le_zero.1 c.2)
        simp only [Program.target, this] at c
        cases c.1
      rw [z]
      rw [show x1 = (x1.1, full g) from Prod.ext rfl e₂.symm] at h1
      exact h1) ⟨hJ, rfl, rfl, rfl, rfl⟩ hj r₁ h₁
  obtain ⟨r₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g₂, v, e, ep, now, al, hz, rd₂⟩ := rounds_on (v := ⟨rid, []⟩) clean tb ent A hw ok hP fits no off keep _ (zero_add _) rfl
    (along_first hP.shape _) z₀ g₁ rd r₂ h₂
  obtain ⟨r₃, h₃, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  have got (w) : gotTo p r₂.1.2.1 w v.len = gotOf p r₂.1.2.1 w := funext fun x => by
    simp only [gotTo, gotOf, e, hP.shape.round_last x, and_true]
  obtain ⟨g₃, b₃⟩ := all_support (n := n) _
    (fun w l => (∃ u, l.1 = .live { p.live ν w v with sent := u, got := gotOf p r₂.1.2.1 w }) ∧ l.2 = some (p.prog, v.rid))
    (fun w _ l => l.1 = .passed v.rid (Live.result { p.live ν w v with got := gotOf p r₂.1.2.1 w } (hid.mix p.known) w) ∧ l.2 = some (p.prog, v.rid))
    (fun w hw s hs ⟨⟨u, hu⟩, jn⟩ r hr => by
      have hu : (abs s).runs w n = _ := hu
      have zero := along_verdict (ν := ν) (o := r₂.1.2.2) ok hP fits al e
        (fun l => by_contra fun c => no _ (.inr ⟨ep ▸ follows_depth hP.shape al e, l, ep ▸ c⟩)) hw fun j => by
          have := (rd₂ j).1
          unfold Said at this
          rw [if_neg (show ¬ v.len < p.prog.last by omega)] at this
          split_ifs at this with ht
          · rw [this]; simp only [Sent.toward, hw, true_and]
          · rw [this, if_neg fun c => ht (hP.shape.preparers.1 c.1)]; rfl
      rw [Post.tab_all clean, ← hs.table tb] at zero
      obtain ⟨i, hy⟩ := A.call hs.1 (fun ⟨_, e⟩ => nomatch e) ((program_live hu rfl).2 _) hr
      simp only [taken, engine, hu] at hy
      rw [if_pos ⟨e, fun x c => by exact Option.isSome_iff_exists.2 ⟨_, if_pos c⟩, fun c _ => zero c⟩] at hy
      have ey := (Prod.mk.inj (Prod.mk.inj (mem_lawWith_pure.1 hy)).1).2
      refine ⟨⟨i, by rw [ey]; exact hs.2⟩, ⟨?_, by rw [ey]; exact jn⟩, fun l ne => by simp only [ey, spot, put_ne _ ne]⟩
      rw [← hs.table tb, ey]
      exact put_self ..) g₂ (fun w hw => ⟨((rd₂ w).2 hw).1.imp fun _ c => got w ▸ c.1, ((rd₂ w).2 hw).2⟩) r₃ h₃
  refine ⟨g₃.1, g₃.2, e ▸ now ▸ hz, v, ep, ?_, fun j hj => ⟨ep ▸ ((b₃ j).1 hj).1, now, ep ▸ ((b₃ j).1 hj).2⟩⟩
  exact ep ▸ along_passed (ν := ν) ok hP.shape fits al e fun j _ => rfl

end MoulinCores.Run.Signs
