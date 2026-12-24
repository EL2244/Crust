# settings for CPU $w: GOAMD64=v3 (v4 gave the same times), profile-guided optimisation, no bounds checks
case $w in neoverse*) a=arm; lv=v8.2,lse,crypto;; *) a=x86; lv=v3;; esac
pgo=$CMP/build/circl.pgo; [ -f $pgo ] || { CC=$CMP/cc/gcc14-$a go build -tags prof -ldflags=-checklinkname=0 -o $CMP/build/circl-prof . && $CMP/build/circl-prof $pgo.new && mv "$pgo.new" "$pgo"; }; GC=-B
