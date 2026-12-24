import MoulinProg.PBack
import MoulinProg.POut
import MoulinProg.PNextCode
/-! The packed batch: what the steps on the replies share. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
/-- The setting of a step on the reply y, which the process keeps as x. -/
structure Step (o : Ops) (R : Par) (i : Place) (rid : Y) (v : View) (key : E2E.Vec) (tr : List Reply) (y : Spec.Got) (rc : Nat) (x : Reply)
    (px sx res hd ks inp ix z : Vec) : Prop where
  at' : At R i hd px sx z
  keys : Keys o R i rid v.s key hd ks
  early : Early R i v.s tr px sx
  loc : Located (runPlan R i tr.length rc) y inp ix
  res : res.size = 4 ∧ rd res 0 ≤ 40000
  sum : x.com.sum = y.1.x.com.sum
  ents : x.com.ents = y.1.x.com.ents
  prv : x.prv.gS = y.1.x.prv.gS ∧ x.prv.gW = y.1.x.prv.gW
  word : x.com.word = match y.1.x.com.word with
    | .salt b => if tr.length = 1 then auditOf (nAud R) (nPairs R) b (o.ro (.pub (.audit rid b))).byte else .salt b
    | w => w
/-- The state and the message after the reply x. -/
structure Next (R : Par) (i : Place) (v : View) (key : E2E.Vec) (tr : List Reply) (x : Reply) (px sx res hd ks px' sx' res' : Vec) : Prop where
  early : Early R i v.s (tr ++ [x]) px' sx'
  wrote : Wrote { R.send v key i (tr ++ [x]) with seeds := [] }
    (if (R.send v key i (tr ++ [x])).seeds = [] then [] else (audOf R ((tr ++ [x]).map (·.com))).map (seedAt ks)) (rd res 0) (mx R.task) hd sx' res'
/-- Sizes and ranges stay. -/
structure Same (px sx px' sx' : Vec) : Prop where
  spx : px'.size = px.size
  bpx : Bnd px' 256
  ssx : sx'.size = sx.size
  bsx : Bnd sx' 256
variable {o : Ops} {R : Par} {i : Place} {rid : Y} {v : View} {key : E2E.Vec} {tr : List Reply} {y : Spec.Got} {rc : Nat} {x : Reply}
  {px sx res hd ks inp ix z : Vec}
theorem word_ok (hp : R.pk) (hR : R.Ok) {r : Nat} {w : Word} (h : wordForm w (wordPlan R r)) :
    (r ≠ 1 → R.WordP r w) ∧ (r ≤ 1 → ∃ b, w = .salt b ∧ Octs 64 b) ∧ (r = 5 → ∃ l, w = .wrnd l ∧ l.length = 1536 * R.K) ∧
    (r = 9 → ∃ l, w = .vals l ∧ l.length = 248 * R.task.G * R.kap) ∧ (1 < r → ∀ b, w ≠ .salt b) := by
  have hK := (task_eq hp hR).2.2.2.1
  simp only [wordPlan, if_neg (show ¬ R.kind ≠ .batch from fun e => e hp.1), hp, if_true, true_and] at h
  by_cases c1 : r ≤ 1
  · rw [if_pos c1] at h
    cases w <;> simp only [wordForm, Par.WordP, Prod.mk.injEq] at h ⊢ <;> try omega
    exact ⟨by omega, fun _ => ⟨_, rfl, h.2⟩, by omega, by omega, by omega⟩
  rw [if_neg c1] at h
  by_cases c5 : r = 5
  · rw [if_pos c5] at h
    cases w <;> simp only [wordForm, Par.WordP, Prod.mk.injEq] at h ⊢ <;> try omega
    exact ⟨fun _ => ⟨c5, by omega⟩, by omega, fun _ => ⟨_, rfl, h.2.symm⟩, by omega, fun _ _ => nofun⟩
  rw [if_neg c5] at h
  by_cases c9 : r = 9
  · rw [if_pos c9] at h
    cases w <;> simp only [wordForm, Par.WordP, Prod.mk.injEq] at h ⊢ <;> try omega
    exact ⟨fun _ => ⟨c9, h.2.symm⟩, by omega, by omega, fun _ => ⟨_, rfl, h.2.symm⟩, fun _ _ => nofun⟩
  rw [if_neg c9] at h
  cases w <;> simp only [wordForm, Par.WordP, Prod.mk.injEq] at h ⊢ <;> try omega
  exact ⟨fun _ => by simp; omega, by omega, by omega, by omega, fun _ _ => nofun⟩
theorem Step.form' (h : Step o R i rid v key tr y rc x px sx res hd ks inp ix z) : R.Form i tr.length x ↔ R.WordP tr.length x.com.word := by
  obtain ⟨f1, -, -, -, f5, f6, f7, -⟩ := h.loc.fits
  have hp := h.at'.pk
  simp only [runPlan, if_pos hp] at f1 f5 f6 f7
  rw [Par.Form, if_pos hp]
  refine ⟨fun a => a.2.1, fun a => ⟨h.sum ▸ f1, a, fun L hL j hj => ?_, h.prv.1 ▸ f6, h.prv.2 ▸ f7⟩⟩
  have := (f5 j).1
  rw [hL] at this
  rw [h.ents]
  simpa only [on, if_pos hj] using this
theorem Step.word' (h : Step o R i rid v key tr y rc x px sx res hd ks inp ix z) (h1 : tr.length ≠ 1) : x.com.word = y.1.x.com.word := by
  rw [h.word]; split
  · next e => rw [if_neg h1, e]
  · rfl
/-- Form holds, but for the draw of the audit. -/
theorem Step.form (h : Step o R i rid v key tr y rc x px sx res hd ks inp ix z) (h1 : tr.length ≠ 1) : R.Form i tr.length x := by
  rw [h.form', h.word' h1]
  exact (word_ok h.at'.pk h.at'.hdr.ok h.loc.fits.2.2.1).1 h1
theorem text_eq (a b c : E2E.Vec) (keys : List Bytes) : plain ({ sum := a, tell := b, give := c }, []) keys =
    List.replicate 64 0 ++ keys.flatten ++ body a ++ body b ++ body c := by
  have e : ids.flatMap (fun _ : Place => ([] : Bytes)) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  simp only [plain, encM, e, List.append_assoc, show body .nil = [] from rfl, List.nil_append, List.flatMap_nil, List.append_nil]
theorem getD_old {α : Type} (l : List α) (a d : α) {k : Nat} (h : k < l.length) : (l ++ [a]).getD k d = l.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_last {α : Type} (l : List α) (a d : α) : (l ++ [a]).getD l.length d = a := by
  simp [List.getD_eq_getElem?_getD]
/-- The draw, the Sum of round 7 and the Words are read from their rounds alone. -/
theorem live_snoc (R : Par) {cs : List Common} (c : Common) (h : 2 ≤ cs.length) : R.live (cs ++ [c]) = R.live cs ∧ R.pDraw (cs ++ [c]) = R.pDraw cs := by
  have e : R.pDraw (cs ++ [c]) = R.pDraw cs := by unfold Par.pDraw; rw [getD_old _ _ _ (by omega)]
  exact ⟨funext fun a => by unfold Par.live; rw [e], e⟩
theorem uSum_snoc {cs : List Common} (c : Common) (h : 6 ≤ cs.length) : Par.uSum (cs ++ [c]) = Par.uSum cs :=
  funext fun t => by unfold Par.uSum; rw [getD_old _ _ _ (by omega)]
theorem opened_snoc (R : Par) {cs : List Common} (c : Common) (h : 10 ≤ cs.length) : R.opened (cs ++ [c]) = R.opened cs :=
  funext fun j => funext fun g => by unfold Par.opened; rw [getD_old _ _ _ (by omega)]
theorem wpub_snoc (_ : R.pk) {cs : List Common} (c : Common) (h : 6 ≤ cs.length) (A : Mat) : wpub A R (cs ++ [c]) = wpub A R cs :=
  funext fun a => funext fun m => by unfold wpub; rw [getD_old _ _ _ (by omega)]
theorem nc_snoc (R : Par) {cs : List Common} (c : Common) (h : 2 ≤ cs.length) : (R.lay (cs ++ [c])).ncA = (R.lay cs).ncA ∧
    ∀ b, prods2 (R.lay (cs ++ [c])) b = prods2 (R.lay cs) b := by
  have e : (R.lay (cs ++ [c])).live = (R.lay cs).live := (live_snoc R c h).1
  refine ⟨funext fun p => funext fun g => by unfold Packed.Layout.ncA; rw [e], fun b => ?_⟩
  have e1 : (R.lay (cs ++ [c])).wform = (R.lay cs).wform := funext fun l => by
    unfold Packed.Layout.wform Packed.Layout.watom; rw [e]
  unfold prods2 Packed.Layout.uprods
  rw [e1]; rfl
theorem logged_cs {e a n l} {cs cs' : List Common} (h : Logged R.task e (R.lay cs) a n l sx) : Logged R.task e (R.lay cs') a n l sx :=
  ⟨h.x', h.y', h.l'⟩
theorem live_ok {cs : List Common} {b aud rows} (h : (cs.getD 1 .nil).word = .draw b aud rows) (hd : R.pDrawOk aud rows) :
    R.pDraw cs = (aud, rows) ∧ R.task.Live (R.live cs) := by
  have e : R.pDraw cs = (aud, rows) := by unfold Par.pDraw; rw [h]; exact if_pos hd
  have nd : aud.Nodup := hd.1.imp fun h => Nat.ne_of_lt h
  have len : ((List.range R.task.Kc).filter (· ∉ aud)).length = R.task.K := by
    have := Index.length_filter_compl nd hd.2.2.1
    have := hd.2.1
    simp only [Task.Kc] at *; omega
  have nd' : ((List.range R.task.Kc).filter (· ∉ aud)).Nodup := List.nodup_range.filter _
  refine ⟨e, fun a ha => ?_, fun a a' ha ha' q => ?_⟩
  · unfold Par.live; rw [e]; dsimp only; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem _)).1
  · unfold Par.live at q
    rw [e] at q; dsimp only at q
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at q
    simp only [Option.getD_some] at q
    exact (List.getElem_inj nd').1 q
/-- The order of the places. -/
theorem order (T : Task) (e : Nat) : e + 8 * (nS T + 12) = xB T e ∧ xB T e + 8 * (nW T + 12) = xQ T e ∧ xQ T e + 8 * T.n2 = xZ T e ∧
    xZ T e + 8 * (T.wd * nD T) = xH T e ∧ xH T e + 22528 * T.Kc = xX T e ∧ xX T e + 8 * xb T 12 = xY T e ∧ xY T e + 8 * xb T 12 = xL T e ∧
    xL T e + 8 * lb T 12 = xM T e ∧ xM T e + 8 * T.b = xX' T e ∧ xX' T e + 57024 * T.K = xY' T e ∧ xY' T e + 57024 * T.K = xU T e ∧
    xU T e + 5184 * T.K = xN T e ∧ xN T e + 8 * (T.κ * T.b) = xD T e ∧ xD T e + 8 * (T.κ * (248 * T.G)) = xC T e ∧
    xC T e + 96 * (2 * T.M1 + 6 * T.M2 + 8) ≤ top T e ∧ xX T e + 33792 * T.Kc ≤ top T e :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by unfold top; omega, by unfold top; omega⟩
theorem xb_le (T : Task) (n : Nat) : xb T n ≤ xb T 12 ∧ lb T n ≤ lb T 12 := by
  rw [show xb T 12 = 25 * T.b + 4346 * T.G from rfl, show lb T 12 = 5 * T.b + 1890 * T.G from rfl]
  unfold xb lb; constructor <;> split <;> omega
theorem Logged.keep {T : Task} {e L a n sx sx' q} (h : Logged T e L a (xb T n) (lb T n) sx) (hb : But q sx sx')
    (hq : ∀ x, xX T e ≤ x → x < xM T e → ¬ q x) : Logged T e L a (xb T n) (lb T n) sx' := by
  have o := order T e
  have l := xb_le T n
  exact ⟨wd_but h.x' hb fun x _ _ => hq x (by omega) (by omega), wd_but h.y' hb fun x _ _ => hq x (by omega) (by omega),
    wd_but h.l' hb fun x _ _ => hq x (by omega) (by omega)⟩
/-- The state reads the room below the check, the first bytes of px, w^pub and the room in px below the check. -/
theorem Early.keep {s : Strm} {px' sx' : Vec} (hp : R.pk) (hR : R.Ok) (h : Early R i s tr px sx) (h1 : px'.size = px.size) (h2 : sx'.size = sx.size)
    (h3 : ∀ n, n < 219232 → rd px' n = rd px n) (h4 : ∀ n, eOf R ≤ n → n < xC R.task (eOf R) → rd sx' n = rd sx n) : Early R i s tr px' sx' := by
  have o := order R.task (eOf R)
  obtain ⟨-, -, hκ, hK, -⟩ := task_eq hp hR
  have k32 : R.K ≤ 32 := by rw [← hK]; exact Nat.le_of_eq R.task.K_eq
  have bT : R.T ≤ 80 := nKit_le
  have l := xb_le R.task (min (tr.length + 3) 12)
  rw [hκ, hK] at o
  have w : ∀ {p : Nat} [FermatPrime p] {ws a n : Nat} {f : Nat → Zp p}, Wd ws sx a n f → eOf R ≤ a → a + ws * n ≤ xC R.task (eOf R) → Wd ws sx' a n f :=
    fun g a b => g.keep h2 fun k c d => h4 k (by omega) (by omega)
  refine ⟨w h.a (by omega) (by omega), fun a => w (h.b a) (by omega) (by omega), fun a => w (h.q a) (by omega) (by omega), w h.z (by omega) (by omega),
    fun a b => w (h.hat a b) (by omega) (by omega), fun a => ⟨(h.live a).1, fun t ht => (h3 _ (by omega)).trans ((h.live a).2 t ht)⟩,
    fun a => ⟨w (h.log a).x' (by omega) (by omega), w (h.log a).y' (by omega) (by omega), w (h.log a).l' (by omega) (by omega)⟩,
    fun a => w (h.mix a) (by omega) (by omega), fun a b => w (h.x' a b) (by omega) (by omega), fun a b => w (h.y' a b) (by omega) (by omega),
    fun a b => w (h.nc a b) (by omega) (by omega), fun a b => w (h.up a b) (by omega) (by omega),
    fun a => Wd.keep (h.wp a) h1 fun k _ _ => h3 k (by omega), fun a t ht => ?_, fun a b => w (h.td a b) (by omega) (by omega)⟩
  rw [h3 _ (by omega)]; exact h.cand a t ht
/-- From round 12 on, a reply changes nothing that the state reads. -/
theorem Early.snoc {s : Strm} (hp : R.pk) (hR : R.Ok) (h : Early R i s tr px sx) (h10 : 10 ≤ tr.length) (x : Reply) :
    Early R i s (tr ++ [x]) px sx ∧ R.onS (vw s) i (tr ++ [x]) = R.onS (vw s) i tr ∧ R.onW (vw s) i (tr ++ [x]) = R.onW (vw s) i tr ∧
    R.onQ (vw s) i (tr ++ [x]) = R.onQ (vw s) i tr := by
  have e1 : R.onS (vw s) i (tr ++ [x]) = R.onS (vw s) i tr := funext fun n => onS_snoc hp hR s x (by omega) fun _ => by omega
  have e2 : R.onW (vw s) i (tr ++ [x]) = R.onW (vw s) i tr := funext fun n => onW_snoc hp hR s x (by omega) fun _ => by omega
  have e3 := onQ_snoc (i := i) hp hR s x (show 1 ≤ tr.length by omega)
  have lc : 10 ≤ (tr.map (·.com)).length := by simpa using h10
  have l1 := live_snoc R x.com (show 2 ≤ (tr.map (·.com)).length by omega)
  have l2 := nc_snoc R x.com (show 2 ≤ (tr.map (·.com)).length by omega)
  have l3 := opened_snoc R x.com lc
  have l4 : R.candP (tr.map (·.com) ++ [x.com]) = R.candP (tr.map (·.com)) := funext fun a => by unfold Par.candP; rw [l3]
  have l5 : R.cand (tr.map (·.com) ++ [x.com]) = R.cand (tr.map (·.com)) := funext fun a => by unfold Par.cand; rw [l4]
  have l6 : (R.lay (tr.map (·.com) ++ [x.com])).tdA = (R.lay (tr.map (·.com))).tdA := funext fun j => funext fun g => by
    unfold Packed.Layout.tdA; rw [show (R.lay (tr.map (·.com) ++ [x.com])).word = (R.lay (tr.map (·.com))).word from l3]
  have m : min (tr.length + 3) 12 = 12 := by omega
  refine ⟨?_, e1, e2, e3⟩
  have hl := h.log (by omega)
  rw [m] at hl
  constructor <;> try simp only [e1, e2, e3, List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil, l1.1,
    l2.1, l2.2, l4, l5, l6, uSum_snoc x.com (show 6 ≤ (tr.map (·.com)).length by omega), wpub_snoc hp x.com (show 6 ≤ (tr.map (·.com)).length by omega)]
  · exact h.a
  · exact h.b
  · exact h.q
  · exact h.z
  · intro a; omega
  · exact fun _ => h.live (by omega)
  · rw [show min (tr.length + (0 + 1) + 3) 12 = 12 by omega]; exact fun _ => logged_cs hl
  · exact fun _ => h.mix (by omega)
  · exact fun _ => h.x' (by omega)
  · exact fun _ => h.y' (by omega)
  · exact fun _ => h.nc (by omega)
  · exact fun _ => h.up (by omega)
  · exact fun _ => h.wp (by omega)
  · exact fun _ => h.cand h10
  · exact fun _ => h.td h10
theorem Early.logP {s : Strm} (ha : At R i hd px sx z) (h : Early R i s tr px sx) (h10 : 10 ≤ tr.length) : LogP R i (off R.task (eOf R))
    (tr.map (·.com)) (R.onS (vw s) i tr) (R.onW (vw s) i tr) (R.onQ (vw s) i tr) hd px sx := by
  have o := order R.task (eOf R)
  obtain ⟨-, -, hκ, hK, -⟩ := task_eq ha.pk ha.hdr.ok
  obtain ⟨-, -, r2, r3, r4⟩ := ha.room
  have v := ha.dims.vals.2.2.2.2.2.2.2.2.2.2.2
  have hl := h.log (by omega)
  have lg := R.task.M1_eq
  rw [show min (tr.length + 3) 12 = 12 by omega] at hl
  have e1 : xb R.task 12 = 25 * R.task.b + 4346 * R.task.G := rfl
  have e2 : R.task.nrel - 2 * R.task.R = lb R.task 12 := by omega
  rw [hκ, hK] at o
  refine ⟨h.a, hl.x', hl.y', e2 ▸ hl.l', h.mix (by omega), h.b, h.q, h.x' (by omega), h.y' (by omega), h.up (by omega), h.nc (by omega), h.td h10,
    ?_, ?_, ?_⟩
  · simp only [off, List.mem_cons, List.mem_nil_iff, or_false]; omega
  · simp only [off]; omega
  · simp only [off, chkSec, chkPub]; omega
end Threshold.JPf.Pk
