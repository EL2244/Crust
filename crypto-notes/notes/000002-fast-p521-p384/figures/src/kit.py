# kit.py: a small SVG kit for figures 540 units wide.
import re, html, os, subprocess, math
P=dict(orange="#E69F00",vermil="#B3282D",blue="#0072B2",green="#009E73",sky="#56B4E9",purple="#CC79A7",
 ink="#1b1f23",sub="#555e68",faint="#8b949e",outline="#9aa3ad",line="#c5cbd3",rule="#e6eaee",wash="#f3f5f7",grid="#eef1f4",
 orangeWash="#fdf0d5",blueWash="#e3f0f9",skyWash="#e8f4fc",vermilWash="#f8dfdf",greenWash="#dff3ec",
 g1="#515b68",g2="#7d8896",g3="#aab3bf",g4="#c4cbd3",g5="#dde2e8",g6="#eef1f4")
P['red']=P['vermil']; P['redWash']=P['vermilWash']   # a red that stays apart from orange without red or green cones
LETTERS={"#e69f00":"#A86400","#b87e00":"#A86400","#b87d00":"#A86400","#56b4e9":"#1B76A8","#2f8fc6":"#1B76A8","#009e73":"#007F5C","#cc79a7":"#B0508A","#8b949e":"#6e7781","#7d8896":"#6e7781"}   # darker shades for letters: contrast 4.5 on white
C=dict(sigma=P['orange'],t=P['blue'],e=P['green'],w=P['vermil'],eta=P['purple'])   # the set's fixed colours
FONT="Inter, Helvetica, Arial, sans-serif"; MATH="'Source Serif 4', 'DejaVu Serif', serif"
def esc(s): return html.escape(str(s),quote=False)
class SVG:
    def __init__(s,w=540,h=800,aria=""): s.w=w;s.h=h;s.parts=[];s.defs={};s.aria=aria
    def add(s,x): s.parts.append(x); return s
    def text(s,x,y,t,size=16,color=P['ink'],bold=False,anchor="start",caps=False,lh=1.3,rotate=None,halo=False,font=FONT,opacity=None):
        ls=str(t).split("\n"); tr=f' transform="rotate({rotate} {x} {y})"' if rotate else ""
        hl=' paint-order="stroke" stroke="white" stroke-width="4" stroke-linejoin="round"' if halo else ""
        op=f' opacity="{opacity}"' if opacity else ""
        sp="".join(f'<tspan x="{x:.2f}" dy="{0 if i==0 else size*lh:.2f}">{esc(l.upper() if caps else l)}</tspan>' for i,l in enumerate(ls))
        s.parts.append(f'<text x="{x:.2f}" y="{y:.2f}" font-family="{font}" font-size="{size}" font-weight="{600 if bold else 400}" fill="{color}" text-anchor="{anchor}"'+(' letter-spacing="0.06em"' if caps else "")+hl+op+tr+f'>{sp}</text>'); return y+(len(ls)-1)*size*lh
    def math(s,x,y,t,size=19,color=P['ink'],anchor="start",bold=False,halo=False,rotate=None):
        """one line of mathematics: letters (Latin, Greek) italic serif, digits and signs upright. _{..} or _x subscript, ^{..} or ^x superscript, {#RRGGBB|...} coloured run, "..." upright Inter words."""
        out=[];i=0
        def run(txt,fs,dy,col):
            for m in re.finditer(r'"([^"]*)"|([A-Za-zα-ωΑ-Ω]+)|([^"A-Za-zα-ωΑ-Ω]+)',txt):
                if m.group(1) is not None: a=f'font-family="{FONT}" font-size="{fs*.86:.2f}"'; v=m.group(1)
                elif m.group(2): a=f'font-style="italic" font-size="{fs:.2f}"'; v=m.group(2)
                else: a=f'font-size="{fs:.2f}"'; v=m.group(3)
                out.append((a,v,dy,col))
        def parse(t,fs,dy,col):
            i=0;buf=""
            while i<len(t):
                c=t[i]
                if c=='"': j=t.index('"',i+1); buf+=t[i:j+1]; i=j+1; continue
                if c in '_^' and i+1<len(t):
                    if buf: run(buf,fs,dy,col); buf=""
                    if t[i+1]=='{': j=t.index('}',i); inner=t[i+2:j]; i=j+1
                    else: inner=t[i+1]; i+=2
                    run(inner,max(fs*.70,min(fs*.82,13.6)),dy+(fs*.22 if c=='_' else -fs*.36),col); continue
                if c=='{' and t[i+1]=='#':
                    if buf: run(buf,fs,dy,col); buf=""
                    k=t.index('|',i); depth=1;j=k+1
                    while depth: depth+= (t[j]=='{')-(t[j]=='}'); j+=1
                    parse(t[k+1:j-1],fs,dy,t[i+1:k]); i=j; continue
                buf+=c;i+=1
            if buf: run(buf,fs,dy,col)
        parse(t,size,0,color)
        sp="";cur=0
        for k in range(1,len(out)):                          # the hook of an italic f leans into a bracket or an exponent
            if 'italic' in out[k-1][0] and out[k-1][1].endswith('f') and (out[k][1][0] in '()[]′,' or out[k][2]<out[k-1][2]): out[k]=(out[k][0]+f' dx="{size*.1:.2f}"',)+out[k][1:]
        for a,v,dy,col in out: sp+=f'<tspan dy="{dy-cur:.2f}" fill="{col}" {a}>{esc(v)}</tspan>'; cur=dy
        hl=' paint-order="stroke" stroke="white" stroke-width="4" stroke-linejoin="round"' if halo else ""
        tr=f' transform="rotate({rotate} {x} {y})"' if rotate else ""
        s.parts.append(f'<text xml:space="preserve" x="{x:.2f}" y="{y:.2f}" font-family="{MATH}" font-weight="{600 if bold else 400}" text-anchor="{anchor}"{hl}{tr}>{sp}</text>'); return s
    def _st(s,color,w,dash,cap,op): return f'stroke="{color}" stroke-width="{w}"'+(f' stroke-dasharray="{dash}"' if dash else "")+(f' stroke-linecap="{cap}"' if cap else "")+(f' stroke-opacity="{op}"' if op is not None else "")
    def line(s,x1,y1,x2,y2,color=P['rule'],w=1,dash=None,cap=None,opacity=None,arrow=False): 
        if arrow: return s.path(f"M{x1:.2f},{y1:.2f} L{x2:.2f},{y2:.2f}",color=color,w=w,dash=dash,arrow=True,opacity=opacity)
        s.parts.append(f'<line x1="{x1:.2f}" y1="{y1:.2f}" x2="{x2:.2f}" y2="{y2:.2f}" {s._st(color,w,dash,cap,opacity)}/>'); return s
    def rect(s,x,y,w,h,fill="none",stroke="none",sw=1,r=0,dash=None,opacity=None):
        s.parts.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}" rx="{r}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"'+(f' stroke-dasharray="{dash}"' if dash else "")+(f' opacity="{opacity}"' if opacity is not None else "")+'/>'); return s
    def circle(s,x,y,r,fill="none",stroke="none",sw=1,dash=None): s.parts.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"'+(f' stroke-dasharray="{dash}"' if dash else "")+'/>'); return s
    def dot(s,x,y,color=P['ink'],r=4.5,ring=2): s.circle(x,y,r+ring,fill="white"); return s.circle(x,y,r,fill=color)   # event dot with white ring
    def path(s,d,color=P['sub'],w=1.2,fill="none",dash=None,opacity=None,arrow=False,fillop=None,cap="round"):
        mk=""
        if arrow: s.defs[color]=1; mk=f' marker-end="url(#ah-{color[1:]})"'
        s.parts.append(f'<path d="{d}" fill="{fill}" {s._st(color,w,dash,cap,opacity)} stroke-linejoin="round"'+(f' fill-opacity="{fillop}"' if fillop is not None else "")+mk+'/>'); return s
    def poly(s,pts,color=P['sub'],w=1.2,fill="none",closed=False,**k): return s.path(" ".join(("M" if i==0 else "L")+f"{x:.2f},{y:.2f}" for i,(x,y) in enumerate(pts))+(" Z" if closed else ""),color=color,w=w,fill=fill,**k)
    def wire(s,x1,y1,x2,y2,color=P['sub'],w=1.4,bend=.5,**k): h=(y2-y1)*bend; return s.path(f"M{x1:.2f},{y1:.2f} C{x1:.2f},{y1+h:.2f} {x2:.2f},{y2-h:.2f} {x2:.2f},{y2:.2f}",color=color,w=w,**k)  # vertical-flow curve
    def bracket(s,x1,x2,y,label=None,color=P['sub'],up=False,math=False,size=16,w=1.2):
        k=-5 if up else 5; s.path(f"M{x1:.2f},{y:.2f} v{k} H{x2:.2f} v{-k}",color=color,w=w)
        if label: (s.math if math else s.text)((x1+x2)/2,y+(-10 if up else 5+size*1.1),label,size=size,color=color,anchor="middle",bold=not math)
        return s
    def rich(s,x,y,t,size=16,color=P['ink'],bold=False,anchor="start",lh=1.3):
        """Inter words with mathematics between dollar signs, e.g. "The register holds $2P$ and $t$"; inside $..$ the math syntax without quotes; several lines by newline; {#hex|..} inside $..$ colours."""
        for ln in str(t).split("\n"):
            segs=ln.split("$"); sp=""; cur=0
            for k,g in enumerate(segs):
                if not g: continue
                if k%2==0: sp+=f'<tspan dy="{-cur:.2f}" fill="{color}" font-family="{FONT}" font-size="{size}">{esc(g)}</tspan>'; cur=0
                else:
                    tmp=SVG(10,10); tmp.math(0,0,g,size=size*1.06,color=color); inner=re.search(r'<text[^>]*>(.*)</text>',tmp.parts[0]).group(1)
                    if cur: inner=inner.replace('dy="0.00"',f'dy="{-cur:.2f}"',1)
                    sp+=f'<tspan font-family="{MATH}">{inner}</tspan>'
                    cur=sum(float(z) for z in re.findall(r'dy="(-?[0-9.]+)"',inner)) + (cur if cur else 0)
                    cur=0 if abs(cur)<.01 else cur
            s.parts.append(f'<text xml:space="preserve" x="{x:.2f}" y="{y:.2f}" font-weight="{600 if bold else 400}" text-anchor="{anchor}">{sp}</text>'); last=y; y+=size*lh
        return last
    def title(s,t,sub=None,x=24,y=38):
        yy=s.rich(x,y,t,size=22,bold=True,lh=1.22)
        if sub: yy=s.rich(x,yy+25,sub,size=15.5,color=P['sub'],lh=1.32)
        return yy
    def band(s,y,name,gloss=None,x=24): s.text(x,y,name,size=13.5,color=P['faint'],bold=True,caps=True); 
    def rule(s,y,x1=24,x2=None): return s.line(x1,y,x2 or s.w-24,y,color=P['rule'],w=1)
    def render(s):
        body=re.sub(r'<text.*?</text>',lambda m:re.sub(r'fill="(#[0-9A-Fa-f]{6})"',lambda c:f'fill="{LETTERS.get(c[1].lower(),c[1])}"',m[0]),''.join(s.parts),flags=re.S)
        d="".join(f'<marker id="ah-{c[1:]}" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" markerUnits="userSpaceOnUse" orient="auto"><path d="M0,0 L10,5 L0,10 z" fill="{c}"/></marker>' for c in s.defs)
        return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {s.w} {s.h}" width="{s.w}" height="{s.h}" role="img" aria-label="{html.escape(s.aria)}"><defs>{d}</defs><rect width="{s.w}" height="{s.h}" fill="white"/>{body}</svg>'
    def save(s,name,look=False):
        """writes ../name.svg and ../name.png and prints the layout check (render.py)"""
        here=os.path.dirname(os.path.abspath(__file__)); path=os.path.join(here,"..",os.path.basename(name)+".svg")
        open(path,"w").write(s.render())
        r=subprocess.run(["python3",os.path.join(here,"render.py"),path]+(["--look"] if look or os.environ.get("LOOK") else []),capture_output=True,text=True); print(r.stdout+r.stderr)
def check(prog,ref,vars,trials=20,p=2**127-1):
    """prog: list of (out, op, a, b) with op in * + - (names or ints); ref: dict name -> python function(dict)->value; evaluates prog on random inputs mod p and compares."""
    import random
    for _ in range(trials):
        env={v:random.randrange(p) for v in vars}; e0=dict(env)
        for o,op,a,b in prog:
            A=env[a] if isinstance(a,str) else a; B=env[b] if isinstance(b,str) else b
            env[o]=(A*B if op=='*' else A+B if op=='+' else A-B)%p
        for k,f in ref.items(): assert env[k]==f(e0)%p,(k)
    return True
DBL2=[('u','*','w','w'),('t2','*','t','t'),('e2','*','e','e'),('G','*','s','e'),('F','-','G','u'),('H','*','t2','F'),('tp','*','F','F'),('etap','*','eta','F'),('sp','*','e2','G'),('wp','-','H','sp'),('ep','-','wp','tp')]  # in: w,t,e,s,eta
